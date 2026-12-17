-- Prove2me | solution 1 for MmsApsXos.uniform_gap_69_250
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:55:37.565934+00:00
-- url     : https://prove2.me/submissions/0651d81b-c6de-4a73-9e99-245a3cac1dc9

import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes
import Definitions.hex_36.hex_ab.Def_MmsApsXos_Algorithm2
noncomputable section
open MmsApsXos Real
private lemma tangent {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) :
    (x - a * log x) - (y - a * log y) ≤ (1 - a / x) * (x - y) := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have := mul_le_mul_of_nonneg_left h ha
  field_simp at this ⊢
  nlinarith

private def L (a e x : ℝ) := 3/(4*a)*(x-(e+a)*log x)
private def H (a e x : ℝ) := 1/(2*(1-3*a))*(x-(e+12*a-3)*log x)
private def dl (a e x : ℝ) := 3/(4*a)*(1-(e+a)/x)
private def dh (a e x : ℝ) := 1/(2*(1-3*a))*(1-(e+12*a-3)/x)
private def pot (a e b x : ℝ) := if x ≤ b then L a e x else L a e b + H a e x - H a e b
private lemma slope_cmp {a e x : ℝ} (ha : 3/11 ≤ a) (ha1 : a<1/3)
    (hx : 3*a+e ≤ x) (hx0 : 0<x) : dl a e x ≤ dh a e x := by
  have ha0 : 0<a := by linarith
  have hp : 0<1-3*a := by linarith
  unfold dl dh
  field_simp
  nlinarith [mul_nonneg (show 0≤11*a-3 by linarith) (sub_nonneg.mpr hx)]

private lemma pot_tan {a e b x y : ℝ} (ha : 3/11 ≤ a) (ha1 : a<1/3) (he : 0≤e)
    (hb : 3*a+e ≤ b) (hy : 0<y) (hyx : y ≤ x) :
    pot a e b x - pot a e b y ≤
      (if 3*a ≤ x-e then dh a e x else dl a e x)*(x-y) := by
  have ha0 : 0<a := by linarith
  have hp : 0<1-3*a := by linarith
  have hx := hy.trans_le hyx
  have hlt {z w : ℝ} (hz : 0<z) (hw : 0<w) : L a e z - L a e w ≤ dl a e z*(z-w) := by
    unfold L dl
    nlinarith [mul_le_mul_of_nonneg_left (tangent (show 0 ≤ e+a by linarith) hz hw)
      (by positivity : 0 ≤ 3/(4*a))]
  have hht {z w : ℝ} (hz : 0<z) (hw : 0<w) : H a e z - H a e w ≤ dh a e z*(z-w) := by
    unfold H dh
    nlinarith [mul_le_mul_of_nonneg_left (tangent (show 0 ≤ e+12*a-3 by linarith) hz hw)
      (by positivity : 0 ≤ 1/(2*(1-3*a)))]
  by_cases hxb : x ≤ b
  · simp only [pot,if_pos hxb,if_pos (hyx.trans hxb)]
    split
    next h => exact (hlt hx hy).trans (mul_le_mul_of_nonneg_right (slope_cmp ha ha1 (by linarith) hx) (sub_nonneg.mpr hyx))
    next => exact hlt hx hy
  · have hh : 3*a ≤ x-e := by linarith
    simp only [pot,if_neg hxb,if_pos hh]
    split
    next hyb =>
      have hb0 : 0<b := by linarith
      have hmono : dh a e b ≤ dh a e x := by
        apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 1/(2*(1-3*a)))
        have := div_le_div_of_nonneg_left (show 0≤e+12*a-3 by linarith) hb0 (le_of_not_ge hxb)
        linarith
      have := mul_le_mul_of_nonneg_right ((slope_cmp ha ha1 hb hb0).trans hmono) (sub_nonneg.mpr hyb)
      linarith [hlt hb0 hy,hht hx hb0]
    next => linarith [hht hx hy]

private lemma fbar {a e b r β : ℝ} {n k : ℕ} (ha : 3/11 ≤ a) (ha1 : a<1/3)
    (he : 0≤e) (hr : a+e < r) (hrβ : r≤β) (hb : 3*a+e ≤ b) (hn : 0<n)
    (ht : (k:ℝ)/n ≤ pot a e b β - pot a e b r) : r ≤ gammaF a n β e k := by
  have ha0 : 0<a := by linarith
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hr0 : 0<r := by linarith
  have hp : 0<1-3*a := by linarith
  have hi (j : ℕ) (hj : j+1 ≤ k) :
      r ≤ gammaF a n β e (j+1) ∧
      pot a e b β - pot a e b (gammaF a n β e (j+1)) ≤ (j:ℝ)/n := by
    induction j with
    | zero => simpa [gammaF] using hrβ
    | succ j ih =>
      obtain ⟨hx,hL⟩ := ih (by omega)
      let x := gammaF a n β e (j+1)
      let y := gammaF a n β e (j+2)
      let g := if 3*a ≤ x-e then dh a e x else dl a e x
      have hx0 : 0<x := hr0.trans_le hx
      have hlow : 0<x-e-a := by dsimp only [x]; linarith
      have hstep : g*(x-y)=1/(n:ℝ) := by
        dsimp only [g,y,gammaF]
        change (if 3*a ≤ x-e then _ else _)*(x-(if 3*a ≤ x-e then (1-2*(1-3*a)/((x-e-12*a+3)*n))*x else (1-4*a/(3*(x-e-a)*n))*x)) = _
        split
        next h =>
          have hne : x-e-12*a+3 ≠ 0 := by linarith
          change (1/(2*(1-3*a))*(1-(e+12*a-3)/x))*
            (x-(1-2*(1-3*a)/((x-e-12*a+3)*n))*x) = _
          rw [show 1-(e+12*a-3)/x = (x-e-12*a+3)/x by field_simp; ring]
          generalize hz : x-e-12*a+3 = z at hne ⊢
          field_simp
          ring
        next h =>
          dsimp [dl]
          field_simp
          ring
      have hg : 0<g := by
        dsimp only [g]
        split
        next h =>
          have hhi : (e+12*a-3)/x < 1 := (div_lt_one hx0).mpr (by linarith)
          exact mul_pos (by positivity) (sub_pos.mpr hhi)
        next =>
          exact mul_pos (by positivity) (sub_pos.mpr ((div_lt_one hx0).mpr (by linarith)))
      have hyx : y ≤ x := by
        by_contra! hh
        nlinarith [mul_neg_of_pos_of_neg hg (sub_neg.mpr hh),one_div_pos.mpr hn']
      have hyr : r ≤ y := by
        by_contra! hh
        have htan := pot_tan ha ha1 he hb hr0 hx
        change pot a e b x - pot a e b r ≤ g*(x-r) at htan
        have hlt := mul_lt_mul_of_pos_left (show x-r < x-y by linarith) hg
        have hj' : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
        have ht' := (div_le_div_of_nonneg_right hj' hn'.le).trans ht
        rw [add_div] at ht'
        change pot a e b β - pot a e b x ≤ _ at hL
        linarith
      have htan := pot_tan ha ha1 he hb (hr0.trans_le hyr) hyx
      change pot a e b x - pot a e b y ≤ g*(x-y) at htan
      change pot a e b β - pot a e b x ≤ _ at hL
      refine ⟨hyr,?_⟩
      change pot a e b β - pot a e b y ≤ ((j+1:ℕ):ℝ)/n
      rw [Nat.cast_add_one,add_div]
      linarith
  cases k with
  | zero => exact hrβ
  | succ k => exact (hi k le_rfl).1

private lemma budget {q a t : ℝ} (hq :
    2*(12*q-3)*log (3*q) = (1-3*q)*(3*log 3-4))
    (hq1 : q<1/3) (ha : 3/11 ≤ a) (hat : a<t) (htq : t<q) :
    1 < L a 0 (3*q) + H a 0 1 - H a 0 (3*q) - L a 0 t := by
  have ha0 : 0<a := by linarith
  have ht0 : 0<t := by linarith
  have hq0 : 0<q := by linarith
  have hpa : 0<1-3*a := by linarith
  have hpq : 0<1-3*q := by linarith
  have hc : L q 0 (3*q) + H q 0 1 - H q 0 (3*q) - L q 0 q = 1 := by
    unfold L H
    simp only [zero_add,log_one,mul_zero,sub_zero]
    rw [log_mul (by norm_num : (3:ℝ)≠0) hq0.ne'] at hq ⊢
    field_simp
    nlinarith [congrArg (fun r : ℝ => q*r) hq]
  have hlo : L q 0 (3*q)-L q 0 q ≤ L a 0 (3*q)-L a 0 q := by
    unfold L
    simp only [zero_add]
    field_simp
    nlinarith [mul_nonneg hq0.le (show 0≤q-a by linarith)]
  have hhi : H q 0 1-H q 0 (3*q) ≤ H a 0 1-H a 0 (3*q) := by
    have hl := log_le_sub_one_of_pos (show 0<3*q by positivity)
    unfold H
    simp only [zero_add,log_one,mul_zero,sub_zero]
    field_simp
    nlinarith [mul_nonneg (show 0≤q-a by linarith) (show 0 ≤ 3*q-1-log (3*q) by linarith)]
  have hstrict : L a 0 t < L a 0 q := by
    apply mul_lt_mul_of_pos_left _ (by positivity : 0<3/(4*a))
    have htan := tangent ha0.le ht0 hq0
    have hd' : 0 < 1-a/t := sub_pos.mpr ((div_lt_one ht0).mpr hat)
    simp only [zero_add]
    nlinarith [mul_neg_of_pos_of_neg hd' (sub_neg.mpr htq)]
  linarith


open Finset Set
private lemma crit : ∃ q : ℝ, 69/250<q ∧ q<1/3 ∧
    2*(12*q-3)*log (3*q) = (1-3*q)*(3*log 3-4) := by
  let f (x : ℝ) := 2*(12*x-3)*log (3*x) - (1-3*x)*(3*log 3-4)
  have hc : ContinuousOn f (Icc (69/250) (7/25)) := by
    intro x hx
    have hx' : 69/250 ≤ x := hx.1
    have hp : 3*x ≠ 0 := by linarith
    dsimp [f]
    fun_prop (disch := assumption)
  have hlo : 0 < f (69/250) := by
    have hh := abs_log_sub_add_sum_range_le (x:=43/250) (by norm_num) 5
    norm_num [sum_range_succ] at hh
    dsimp [f]
    norm_num
    linarith [(abs_le.mp hh).1, log_three_lt_d9]
  have hhi : f (7/25) ≤ 0 := by
    have hh := abs_log_sub_add_sum_range_le (x:=4/25) (by norm_num) 5
    norm_num [sum_range_succ] at hh
    dsimp [f]
    norm_num
    linarith [(abs_le.mp hh).2, log_three_gt_d9]
  obtain ⟨q,hq,hfq⟩ := intermediate_value_Icc' (by norm_num : (69/250:ℝ) ≤ 7/25) hc ⟨hhi,hlo.le⟩
  exact ⟨q,lt_of_le_of_ne hq.1 (fun h => by subst q; linarith),by linarith [hq.2],sub_eq_zero.mp hfq⟩

private lemma three_parts {m : ℕ} (T : Finset (Fin m)) (w : Fin m → ℝ) (a : ℝ)
    (hw : ∀ e, 0≤w e) (ha : 0<a) (hsmall : ∀ e ∈ T, w e<a) (hbig : 2*a ≤ ∑ e ∈ T,w e) :
    ∃ P Q R : Finset (Fin m), Disjoint P Q ∧ Disjoint P R ∧ Disjoint Q R ∧
      P ∪ Q ∪ R = T ∧ ∀ X ∈ [P,Q,R], (∑ e ∈ X,w e) ≤ (∑ e ∈ T,w e)/2 := by
  classical
  let h := (∑ e ∈ T,w e)/2
  let F := T.powerset.filter (fun X => (∑ e ∈ X,w e) ≤ h)
  have hF : ∅ ∈ F := by simp [F,h]; linarith
  obtain ⟨P,hP,hmax⟩ := exists_max_image F card ⟨∅,hF⟩
  obtain ⟨hp,hval⟩ := mem_filter.mp hP
  have hPT := mem_powerset.mp hp
  have hne : T \ P ≠ ∅ := by
    intro he
    have := sdiff_eq_empty_iff_subset.mp he
    have hh := le_antisymm hPT this
    subst T
    dsimp [h] at hval
    linarith
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hne
  have heT := (mem_sdiff.mp he).1
  have heP := (mem_sdiff.mp he).2
  have hlarge : h < ∑ j ∈ insert e P,w j := by
    by_contra! hc
    have hi : insert e P ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset heT hPT),hc⟩
    simpa [heP] using hmax _ hi
  let Q := ({e} : Finset (Fin m))
  let R := T \ insert e P
  have hdis : Disjoint (insert e P) R := by rw [Finset.disjoint_left]; simp [R]; tauto
  have hcov : insert e P ∪ R = T := union_sdiff_of_subset (insert_subset heT hPT)
  have hsum := sum_union (f:=w) hdis
  rw [hcov] at hsum
  have hQR : P ∪ Q = insert e P := by ext; simp [Q]
  refine ⟨P,Q,R,by simp [Q,heP],hdis.mono_left (subset_insert _ _),
    hdis.mono_left (by simp [Q]),by rw [hQR,hcov],?_⟩
  intro X hX
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hX
  rcases hX with rfl|rfl|rfl
  · exact hval
  · simp [Q]; linarith [hsmall e heT]
  · dsimp [h] at hlarge
    linarith

private lemma split_ready {m : ℕ} (S T : Finset (Fin m)) (v : Finset (Fin m) → ℝ)
    (a : ℝ) (ha : 0<a) (hs : ∀ e∈T, v {e}<a) (hTS : T ⊆ S) (w : Fin m → ℝ)
    (hw : ∀ e,0≤w e) (hval : ∀ U, U ⊆ S → v U = ∑ e ∈ U,w e) :
    ∃ Bs, IsA3Split v a T Bs := by
  classical
  by_cases h2 : 2*a ≤ v T
  · obtain ⟨P,Q,R,hPQ,hPR,hQR,hcov,hpart⟩ := three_parts T w a hw ha (fun e he => by
      have hh := hval {e} (singleton_subset_iff.mpr (hTS he))
      simpa [hh] using hs e he) (by simpa [hval T hTS] using h2)
    have hPT : P⊆T := hcov ▸ (subset_union_left.trans subset_union_left)
    have hQT : Q⊆T := hcov ▸ (subset_union_right.trans subset_union_left)
    have hRT : R⊆T := hcov ▸ subset_union_right
    have hd (X : Finset (Fin m)) (hX : X⊆T) (hm : X ∈ [P,Q,R]) : a ≤ v (T\X) := by
      have hh := sum_sdiff (f:=w) hX
      rw [hval _ (sdiff_subset.trans hTS)]
      rw [hval _ hTS] at h2
      linarith [hpart X hm]
    by_cases h3 : 3*a ≤ v T
    · have hsum : v T = v P + v Q + v R := by
        rw [hval _ hTS,hval _ (hPT.trans hTS),hval _ (hQT.trans hTS),hval _ (hRT.trans hTS),← hcov,
          sum_union (Finset.disjoint_union_left.mpr ⟨hPR,hQR⟩),sum_union hPQ]
      obtain ⟨X,hX,hXT,hv⟩ : ∃ X ∈ [P,Q,R], X ⊆ T ∧ a ≤ v X := by
        by_cases hp : a≤v P
        · exact ⟨P,by simp,hPT,hp⟩
        by_cases hq : a≤v Q
        · exact ⟨Q,by simp,hQT,hq⟩
        exact ⟨R,by simp,hRT,by linarith⟩
      refine ⟨[X,T\X],fun _ h => by linarith,fun _ => ⟨rfl,?_,?_⟩⟩
      · intro B hB
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
        rcases hB with rfl|rfl
        · exact ⟨hXT,hv⟩
        · exact ⟨sdiff_subset,hd _ hXT hX⟩
      · simp [Finset.disjoint_left]; tauto
    · refine ⟨[T\P,T\Q,T\R],fun _ _ => ⟨rfl,?_,?_⟩,fun h => (h3 h).elim⟩
      · intro B hB
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
        rcases hB with rfl|rfl|rfl
        · exact ⟨sdiff_subset,hd _ hPT (by simp)⟩
        · exact ⟨sdiff_subset,hd _ hQT (by simp)⟩
        · exact ⟨sdiff_subset,hd _ hRT (by simp)⟩
      · intro e
        have hmem : e∈T ↔ e∈P ∨ e∈Q ∨ e∈R := by rw [← hcov]; simp [or_assoc]
        by_cases h : e∈T <;> by_cases hp : e∈P <;> by_cases hq : e∈Q <;>
          by_cases hr : e∈R <;> simp_all
  · exact ⟨[],fun h _ => (h2 h).elim,fun h => (h2 (by linarith)).elim⟩

private noncomputable def valAt {m : ℕ} (p : Fin m → ℝ) (B : Finset (Fin m)) (e : Fin m) :=
  if e ∈ B then p e else 0
private noncomputable def price {m : ℕ} (p : Fin m → ℝ) (B : Finset (Fin m)) := ∑ e, valAt p B e
private noncomputable def countWeight (a x : ℝ) : ℝ :=
  if x < a then 0 else if x < 2*a then 1 else if x < 3*a then 3/2 else 2

private lemma pack_two {m : ℕ} {p : Fin m → ℝ} (hp : ∀ e, 0≤p e) {B C T : Finset (Fin m)}
    (hB : B⊆T) (hC : C⊆T) (hd : Disjoint B C) : price p B + price p C ≤ price p T := by
  unfold price
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have h : e∈B → e∉C := fun he => Finset.disjoint_left.mp hd he
  by_cases hb : e ∈ B <;> by_cases hc : e ∈ C <;> by_cases ht : e ∈ T <;>
    simp_all [valAt] <;> grind

private lemma pack_three {m : ℕ} {p : Fin m → ℝ} (hp : ∀ e, 0≤p e) {B C D T : Finset (Fin m)}
    (hB : B⊆T) (hC : C⊆T) (hD : D⊆T)
    (hd : ∀ e, ([B,C,D].filter (fun X => decide (e∈X))).length ≤ 2) :
    price p B + price p C + price p D ≤ 2*price p T := by
  unfold price
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro e _
  specialize hd e
  by_cases hb : e ∈ B <;> by_cases hc : e ∈ C <;> by_cases hh : e ∈ D <;> by_cases ht : e ∈ T <;>
    simp_all [valAt] <;> first | linarith [hp e] | grind

private lemma local_cost {m : ℕ} {p : Fin m → ℝ} (hp : ∀ e,0≤p e) {S T : Finset (Fin m)}
    {v : Finset (Fin m) → ℝ} {a d : ℝ} (ha : 0<a) (hTS : T ⊆ S) (Bs : List (Finset (Fin m)))
    (hsp : IsA3Split v a T Bs)
    (hmid : a ≤ v T → v T < 2*a → d ≤ price p T)
    (hhi : 2*a ≤ v T → ∀ B ∈ Bs, a ≤ v B → d ≤ price p B) :
    countWeight a (v T) * d ≤ price p T := by
  unfold countWeight
  split
  next => simp only [zero_mul]; exact sum_nonneg fun e _ => by unfold valAt; split <;> first | exact hp e | exact le_rfl
  next h1 =>
    split
    next h2 => simpa using hmid (le_of_not_gt h1) h2
    next h2 =>
      have h2' := le_of_not_gt h2
      split
      next h3 =>
        obtain ⟨hn,hm,hd⟩ := hsp.1 h2' h3
        match Bs with
        | [B,C,D] =>
          have hb := hm B (by simp)
          have hc := hm C (by simp)
          have hh := hm D (by simp)
          linarith [pack_three hp hb.1 hc.1 hh.1 hd, hhi h2' B (by simp) hb.2,
            hhi h2' C (by simp) hc.2,hhi h2' D (by simp) hh.2]
        | [] | [_] | [_,_] | _::_::_::_::_ => simp at hn
      next h3 =>
        obtain ⟨hn,hm,hd⟩ := hsp.2 (le_of_not_gt h3)
        match Bs with
        | [B,C] =>
          have hb := hm B (by simp)
          have hc := hm C (by simp)
          have hdis : Disjoint B C := (List.pairwise_cons.mp hd).1 C (by simp)
          linarith [pack_two hp hb.1 hc.1 hdis,hhi h2' B (by simp) hb.2,hhi h2' C (by simp) hc.2]
        | [] | [_] | _::_::_::_ => simp at hn

private lemma packing {m : ℕ} (p : Fin m → ℝ) (hp : ∀ e,0≤p e) (lam : Finset (Fin m) → ℝ)
    (r : ℝ) (hl : ∀ e, ∑ S ∈ univ.filter (fun S : Finset (Fin m) => e ∈ S), lam S ≤ r) :
    ∑ S, lam S * price p S ≤ r * price p univ := by
  unfold price valAt
  simp only [mem_univ,if_true,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  have hh := mul_le_mul_of_nonneg_right (hl e) (hp e)
  simpa [sum_mul,sum_filter] using hh

private lemma affine (a x : ℝ) (ha : 0<a) (ha' : a≤1/3) (hx : x≤1) :
    (a≤3/11 → 2*(x-a) ≤ (1-a)*countWeight a x) ∧
    (3/11≤a → x-12*a+3 ≤ 2*(1-3*a)*countWeight a x) ∧
    (3/11≤a → 3*(x-a) ≤ 4*a*countWeight a x) := by
  unfold countWeight
  split_ifs <;> refine ⟨fun _ => ?_, fun _ => ?_,fun _ => ?_⟩ <;> linarith

private lemma weighted_affine {ι : Type*} [Fintype ι] (w x y : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i,w i = 1) (A B C : ℝ) (h : ∀ i, 0 < w i → A*x i+B ≤ C*y i) :
    A*(∑ i,w i*x i)+B ≤ C*(∑ i,w i*y i) := by
  have lh : ∑ i,w i*(A*x i+B) = A*(∑ i,w i*x i) + B := by
    simp only [mul_add,sum_add_distrib]
    rw [← sum_mul,hw1,one_mul,mul_sum]
    congr 1; apply sum_congr rfl; intros; ring
  have rh : ∑ i,w i*(C*y i) = C*(∑ i,w i*y i) := by
    rw [mul_sum]; apply sum_congr rfl; intros; ring
  rw [← lh,← rh]
  apply sum_le_sum
  intro i _
  rcases (hw i).eq_or_lt with he|hp
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (h i hp) hp.le

private lemma convert_loss {d Z b n A L : ℝ} (hd : 0≤d) (hn : 0<n) (hA : 0<A)
    (hL : 0<L) (h : Z*d ≤ 1/n*b) (hl : L ≤ A*Z) :
    (1-A/(L*n))*b ≤ b-d := by
  have hh := mul_le_mul_of_nonneg_right hl hd
  have h' := mul_le_mul_of_nonneg_left h hA.le
  have h'' : L*d ≤ A*(1/n*b) := by linarith only [hh,h', show (A*Z)*d = A*(Z*d) by ring]
  have hs := mul_le_mul_of_nonneg_right h'' hn.le
  have he : A*(1/n*b)*n = A*b := by field_simp
  rw [he] at hs
  have hbound : d ≤ A*b/(L*n) := (le_div_iff₀ (mul_pos hL hn)).mpr (by nlinarith)
  convert (sub_le_sub_left hbound b) using 1 <;> ring


private abbrev target : ℝ := 69/250

private lemma numerical {n j : ℕ} (hn : 0<n) (hj : j ≤ n) :
    target < gammaF target n 1 0 j := by
  obtain ⟨q,hq,hq',heq⟩ := crit
  let t := (target+q)/2
  have hat : target<t := by dsimp [t,target]; linarith
  have htq : t<q := by dsimp [t,target]; linarith
  have hb := budget heq hq' (by norm_num [target] : 3/11 ≤ target) hat htq
  apply hat.trans_le
  apply @fbar target 0 (3*q) t 1 n j (by norm_num [target]) (by norm_num [target]) le_rfl
    (by linarith) (by linarith) (by dsimp [target] at *; linarith) hn
  have hj' : (j:ℝ)/(n:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hj)
  exact hj'.trans (by simpa [pot,show ¬(1≤3*q) by linarith,show t≤3*q by dsimp [t,target]; linarith] using hb.le)

private def potVal {m : ℕ} (w : Finset (Fin m) → ℝ) (W : Finset (Fin m) → Fin m → ℝ)
    (M : Finset (Fin m)) := ∑ S, w S * ∑ e ∈ S ∩ M, W S e

private lemma price_rep {m : ℕ} (w : Finset (Fin m) → ℝ) (W : Finset (Fin m) → Fin m → ℝ)
    (M A : Finset (Fin m)) :
    price (fun e => ∑ S, w S * valAt (W S) (S∩M) e) A = potVal w W (M∩A) := by
  classical
  unfold price valAt
  calc
    _ = ∑ e, ∑ S, if e∈S ∩ (M ∩ A) then w S * W S e else 0 := by
      apply sum_congr rfl; intro e _
      by_cases he : e∈A <;> simp [he,Finset.mem_inter,mul_ite]
    _ = _ := by
      rw [sum_comm]; apply sum_congr rfl; intro S _
      rw [mul_sum,← sum_filter]
      congr 1; ext e; simp

private lemma pick_step {m n : ℕ} (hn : 0<n) (M : Finset (Fin m)) (v : Finset (Fin m) → ℝ)
    (w : Finset (Fin m) → ℝ) (W : Finset (Fin m) → Fin m → ℝ)
    (hw : ∀ S, 0≤w S) (hw1 : ∑ S,w S=1)
    (hload : ∀ e, ∑ S ∈ univ.filter (fun S : Finset (Fin m) => e∈S),w S ≤ 1/(n:ℝ))
    (hW : ∀ S e,0≤W S e) (h1 : ∀ S, 0<w S → ∑ e ∈ S,W S e=1)
    (z : ℝ) (hz : 0<z) (hminor : ∀ S,0<w S → ∀ B ⊆ S, z*(∑ e ∈ B,W S e) ≤ v B)
    (hsmall : ∀ e∈M, v {e} < target*z) (k : ℕ) (hk : k+1≤n)
    (hcur : gammaF target n 1 0 k ≤ potVal w W M) (hk0 : 1≤k) :
    ∃ B ⊆ M, target*z ≤ v B ∧ gammaF target n 1 0 (k+1) ≤ potVal w W (M\B) := by
  classical
  let p := fun e => ∑ S,w S*valAt (W S) (S∩M) e
  let b := potVal w W M
  let y := fun S => ∑ e ∈ S∩M,W S e
  let Z := ∑ S,w S*countWeight target (y S)
  let g := gammaF target n 1 0 k
  have hg : target < g := numerical hn (by omega)
  have ha : 0<target := by norm_num [target]
  have hp (e) : 0 ≤ p e := sum_nonneg fun S _ => mul_nonneg (hw S)
    (by unfold valAt; split <;> first | exact hW _ _ | exact le_rfl)
  have htot : price p univ = b := by simpa [p,b] using price_rep w W M univ
  have hne : ∃ S, 0<w S ∧ target≤y S := by
    by_contra! h
    have hh : ∑ S,w S*y S ≤ ∑ S,w S*target := by
      apply sum_le_sum; intro S _
      rcases (hw S).eq_or_lt with h0|h'
      · simp [← h0]
      · exact mul_le_mul_of_nonneg_left (h S h').le h'.le
    rw [← sum_mul,hw1,one_mul] at hh
    exact hg.not_ge (hcur.trans hh)
  let A := M.powerset.filter (fun B => target*z ≤ v B)
  have hA : A.Nonempty := by
    obtain ⟨S,hs,ht⟩ := hne
    exact ⟨S∩M,mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
      (mul_le_mul_of_nonneg_right ht hz.le).trans (by simpa [mul_comm,y] using hminor S hs _ inter_subset_left)⟩⟩
  obtain ⟨B,hB,hmin⟩ := exists_min_image A (price p) hA
  obtain ⟨hBM,hBv⟩ := mem_filter.mp hB
  refine ⟨B,mem_powerset.mp hBM,hBv,?_⟩
  let d := price p B
  have hd : 0≤d := sum_nonneg fun e _ => by unfold valAt; split <;> first | exact hp e | exact le_rfl
  have hres : potVal w W (M\B) = b-d := by
    have h := price_rep w W M (univ\B)
    rw [show M ∩ (univ\B) = M\B by ext; simp] at h
    rw [← h,← htot]
    unfold price d price
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    by_cases he : e∈B <;> simp [valAt,he,p]
  have hlocal (S) (hs : 0<w S) : countWeight target (y S)*d ≤ price p S := by
    let T := S∩M
    let u (X : Finset (Fin m)) := ∑ e ∈ X,W S e
    have hsm : ∀ e∈T, W S e<target := by
      intro e he
      have hh := hminor S hs {e} (singleton_subset_iff.mpr (mem_inter.mp he).1)
      simp at hh
      nlinarith [hsmall e (mem_inter.mp he).2]
    have hst : ∃ Bs, IsA3Split u target T Bs := by
      apply split_ready T T u target ha _ le_rfl (W S) (hW S) (fun _ _ => rfl)
      intro e he
      simpa [u] using hsm e he
    obtain ⟨Bs,hBs⟩ := hst
    have cheap (X : Finset (Fin m)) (hX : X ⊆ T) (hv : target ≤ u X) : d ≤ price p X := by
      apply hmin _ (mem_filter.mpr ⟨mem_powerset.mpr (hX.trans inter_subset_right),?_⟩)
      have hm := hminor S hs X (hX.trans inter_subset_left)
      nlinarith
    apply (local_cost hp ha (inter_subset_left : T⊆S) Bs hBs
      (fun h _ => cheap _ le_rfl h) (fun h X hm hX => ?_)).trans
    · apply sum_le_sum; intro e _
      by_cases he : e∈S <;> by_cases he' : e∈M <;> simp_all [valAt,T]
    · by_cases h3 : 3*target≤u T
      · exact cheap _ ((hBs.2 h3).2.1 X hm).1 hX
      · exact cheap _ ((hBs.1 h (lt_of_not_ge h3)).2.1 X hm).1 hX
  have hZ : Z*d ≤ 1/(n:ℝ)*b := by
    rw [← htot]
    apply le_trans _ (packing p hp w _ hload)
    dsimp only [Z]; rw [sum_mul]; apply sum_le_sum; intro S _
    rcases (hw S).eq_or_lt with he|he
    · simp [← he]
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hlocal S he) he.le
  have hy1 (S) (hs : 0<w S) : y S ≤ 1 := by
    rw [← h1 S hs]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_left (fun e _ _ => hW _ _)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  rw [hres]
  change (if 3*target≤g-0 then _ else _) ≤ _
  by_cases h3 : 3*target≤g
  · rw [if_pos (by simpa using h3)]
    have h := weighted_affine w y (fun S => countWeight target (y S)) hw hw1 1 (3-12*target) (2*(1-3*target))
      (fun S hs => by linarith [(affine target _ ha (by norm_num [target]) (hy1 S hs)).2.1 (by norm_num [target])])
    change 1*b + _ ≤ _*Z at h
    have hh := convert_loss hd (by exact_mod_cast hn : 0<(n:ℝ)) (by norm_num [target]) (by dsimp [target] at *; linarith : 0<g-12*target+3) hZ
      (by linarith : g-12*target+3 ≤ 2*(1-3*target)*Z)
    change (1-2*(1-3*target)/((g-0-12*target+3)*n))*g ≤ _
    simp only [sub_zero]
    by_cases hf : 0≤1-2*(1-3*target)/((g-12*target+3)*n)
    · exact (mul_le_mul_of_nonneg_left hcur hf).trans hh
    · have hnext := numerical hn hk
      simp only [gammaF,sub_zero] at hnext
      change target < (if 3*target ≤ g then _ else _) at hnext
      rw [if_pos h3] at hnext
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hf) (ha.trans hg).le]
  · rw [if_neg (by simpa using h3)]
    have h := weighted_affine w y (fun S => countWeight target (y S)) hw hw1 3 (-3*target) (4*target)
      (fun S hs => by linarith [(affine target _ ha (by norm_num [target]) (hy1 S hs)).2.2 (by norm_num [target])])
    change 3*b + _ ≤ _*Z at h
    have hh := convert_loss hd (by exact_mod_cast hn : 0<(n:ℝ)) (by norm_num [target]) (by linarith : 0<3*(g-target)) hZ
      (by linarith : 3*(g-target) ≤ 4*target*Z)
    change (1-4*target/(3*(g-0-target)*n))*g ≤ _
    simp only [sub_zero]
    by_cases hf : 0≤1-4*target/(3*(g-target)*n)
    · exact (mul_le_mul_of_nonneg_left hcur hf).trans hh
    · have hnext := numerical hn hk
      simp only [gammaF,sub_zero] at hnext
      change target < (if 3*target ≤ g then _ else _) at hnext
      rw [if_neg h3] at hnext
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hf) (ha.trans hg).le]

private structure Cert {m : ℕ} (n : ℕ) (M : Finset (Fin m)) (v : Finset (Fin m) → ℝ) (z : ℝ) where
  w : Finset (Fin m) → ℝ
  W : Finset (Fin m) → Fin m → ℝ
  pos : ∀ S,0≤w S
  total : ∑ S,w S = 1
  inside : ∀ S,0<w S → S⊆M
  load : ∀ e, ∑ S ∈ univ.filter (fun S : Finset (Fin m) => e∈S),w S ≤ 1/(n:ℝ)
  wpos : ∀ S e,0≤W S e
  unit : ∀ S,0<w S → ∑ e ∈ S,W S e=1
  minor : ∀ S,0<w S → ∀ B⊆S, z*(∑ e ∈ B,W S e) ≤ v B

private lemma cert_start {m n : ℕ} {M : Finset (Fin m)} {v : Finset (Fin m) → ℝ} {z : ℝ}
    (C : Cert n M v z) : potVal C.w C.W M = 1 := by
  rw [← C.total]; apply sum_congr rfl
  intro S _
  rcases (C.pos S).eq_or_lt with h|h
  · simp [← h]
  · simp [Finset.inter_eq_left.mpr (C.inside S h),C.unit S h]

private noncomputable def shrink {m n : ℕ} {M : Finset (Fin m)} {v : Finset (Fin m) → ℝ} {z : ℝ}
    (C : Cert (n+1) M v z) (hn : 0 < n) (e : Fin m) : Cert n (M.erase e) v z := by
  classical
  let F := univ.filter (fun S : Finset (Fin m) => e ∉ S)
  let a := ∑ S ∈ F,C.w S
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hh : (∑ S ∈ univ.filter (fun S : Finset (Fin m) => e∈S), C.w S)+a=1 := by
    dsimp [a,F]; rw [sum_filter_add_sum_filter_not,C.total]
  have hl := C.load e
  push_cast at hl
  have ha : 0<a := by
    have : 1/((n:ℝ)+1)<1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  let w' := fun S => if e∈S then 0 else C.w S/a
  have live (S) (h : 0<w' S) : e∉S ∧ 0<C.w S := by
    dsimp [w'] at h
    split at h
    · linarith
    · exact ⟨by assumption,(div_pos_iff_of_pos_right ha).mp h⟩
  refine ⟨w',C.W,?_,?_,?_,?_,C.wpos,fun S h => C.unit S (live S h).2,fun S h => C.minor S (live S h).2⟩
  · intro S; dsimp [w']; split <;> first | exact le_rfl | exact div_nonneg (C.pos _) ha.le
  · rw [show (∑ S,w' S) = ∑ S ∈ F,C.w S/a by simp [F,sum_filter,w',ite_not]]
    rw [← sum_div,div_self ha.ne']
  · intro S h
    obtain ⟨he,hp⟩ := live S h
    exact (subset_erase.mpr ⟨C.inside S hp,he⟩)
  · intro j
    have HH : ∀ S, w' S ≤ C.w S/a := fun S => by dsimp [w']; split <;> first | exact le_rfl | exact div_nonneg (C.pos _) ha.le
    apply (sum_le_sum (fun S _ => HH S)).trans
    rw [← sum_div,div_le_iff₀ ha,one_div_mul_eq_div,le_div_iff₀ hn']
    have hj := C.load j
    push_cast at hj
    have h1 := mul_le_mul_of_nonneg_right hj hn'.le
    have heq : 1/((n:ℝ)+1)*n = 1-1/((n:ℝ)+1) := by field_simp; ring
    linarith

private def Bundled {m : ℕ} (n : ℕ) (M : Finset (Fin m)) (v : Finset (Fin m) → ℝ) (q : ℝ) : Prop :=
  ∃ Q : Fin n → Finset (Fin m), (∀ i, Q i ⊆ M ∧ q≤v (Q i)) ∧ Pairwise (fun i j => Disjoint (Q i) (Q j))

private lemma cons_bundle {m n : ℕ} {M B : Finset (Fin m)} {v : Finset (Fin m) → ℝ} {q : ℝ}
    (hb : B⊆M) (hv : q≤v B) (h : Bundled n (M\B) v q) : Bundled (n+1) M v q := by
  obtain ⟨Q,hQ,hd⟩ := h
  refine ⟨Fin.cons (α:=fun _ => Finset (Fin m)) B Q, ?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using And.intro hb hv
    · simpa using And.intro ((hQ j).1.trans sdiff_subset) (hQ j).2
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro i'
      refine Fin.cases (by simp) (fun j _ => ?_) i'
      simp only [Fin.cons_zero,Fin.cons_succ]
      exact Finset.disjoint_left.mpr fun {_} h1 h2 => (mem_sdiff.mp ((hQ j).1 h2)).2 h1
    · intro i'
      refine Fin.cases (fun _ => ?_) (fun k h => ?_) i'
      · simp only [Fin.cons_zero,Fin.cons_succ]
        exact Finset.disjoint_left.mpr fun {_} h1 h2 => (mem_sdiff.mp ((hQ j).1 h1)).2 h2
      · simpa using hd (fun he => h (congrArg Fin.succ he))

private lemma last_bundle {m n : ℕ} {A : Finset (Fin m)} {v : Finset (Fin m) → ℝ} {z : ℝ}
    (C : Cert n A v z) (M : Finset (Fin m)) (hz : 0<z) (hcur : target < potVal C.w C.W M) :
    Bundled 1 M v (target*z) := by
  have hne : ∃ S, 0<C.w S ∧ target ≤ ∑ e ∈ S∩M,C.W S e := by
    by_contra! hh
    have hle : potVal C.w C.W M ≤ ∑ S,C.w S*target := by
      apply sum_le_sum; intro S _
      rcases (C.pos S).eq_or_lt with h|h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (hh S h).le h.le
    rw [← sum_mul,C.total,one_mul] at hle
    linarith
  obtain ⟨S,hs,ht⟩ := hne
  refine ⟨fun _ => S∩M,fun _ => ⟨inter_subset_right,?_⟩,fun i j hij => (hij (Subsingleton.elim _ _)).elim⟩
  have hh := C.minor S hs (S∩M) inter_subset_left
  nlinarith

private lemma small_run {m n : ℕ} {A : Finset (Fin m)} {v : Finset (Fin m) → ℝ} {z : ℝ}
    (C : Cert n A v z) (hn : 0<n) (hz : 0<z) (r : ℕ) (hr : 1≤r) (M : Finset (Fin m))
    (hsm : ∀ e∈M, v {e}<target*z) (k : ℕ) (hk : 1≤k) (hkr : k+r=n+1)
    (hcur : gammaF target n 1 0 k ≤ potVal C.w C.W M) : Bundled r M v (target*z) := by
  induction r generalizing k M with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => exact last_bundle C M hz ((numerical hn (by omega)).trans_le hcur)
    | succ r =>
      obtain ⟨B,hB,hv,hrem⟩ := pick_step hn M v C.w C.W C.pos C.total C.load C.wpos C.unit z hz C.minor
        hsm k (by omega) hcur hk
      apply cons_bundle hB hv
      exact ih (by omega) (M\B) (fun e he => hsm e (mem_sdiff.mp he).1) (k+1) (by omega) (by omega) hrem

private lemma allocate {m : ℕ} (n : ℕ) (hn : 0<n) (M : Finset (Fin m)) (v : Finset (Fin m) → ℝ)
    (z : ℝ) (hz : 0<z) (C : Cert n M v z) : Bundled n M v (target*z) := by
  induction n generalizing M with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      apply last_bundle C M hz
      rw [cert_start]; norm_num [target]
    | succ n =>
      by_cases hlarge : ∃ e∈M, target*z ≤ v {e}
      · obtain ⟨e,he,hv⟩ := hlarge
        apply cons_bundle (singleton_subset_iff.mpr he) hv
        simpa [sdiff_singleton_eq_erase] using ih (by omega) (M.erase e) (shrink C (by omega) e)
      · apply small_run C hn hz _ hn M (by simpa using hlarge) 1 le_rfl (by omega)
        simp [gammaF,cert_start]

private lemma bundled_mms {m n : ℕ} (hn : 0<n) {v : Finset (Fin m) → ℝ} (hv : Monotone v)
    {q : ℝ} (h : Bundled n univ v q) : q ≤ LittleCharity.MMS.mms v n univ := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨Q,hQ,hd⟩ := h
  let P (e : Fin m) : Fin n := if h : ∃ i, e ∈ Q i then h.choose else 0
  apply le_trans _ (le_ciSup (Set.finite_range _).bddAbove P)
  apply le_ciInf
  intro i
  apply (hQ i).2.trans (hv ?_)
  intro e he
  have hh : ∃ j, e∈Q j := ⟨i,he⟩
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simp only [P,dif_pos hh]
  by_contra hne
  exact Finset.disjoint_left.mp (hd hne) hh.choose_spec he

theorem solution {m n : ℕ} (hn : 0<n) (v : Finset (Fin m) → ℝ) (hv : DSICHardRev.IsXOS v) :
    (69/250 : ℝ)*AnyPriceShare.Bidding.anyPriceDual (1/(n:ℝ)) v univ ≤ LittleCharity.MMS.mms v n univ := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have ha : 0<target := by norm_num [target]
  obtain ⟨W,hW,hw,he⟩ := hv
  have hm : Monotone v := by
    intro S T hST
    rw [he,he]
    exact sup'_le _ _ fun w h => (sum_le_sum_of_subset_of_nonneg hST (fun j _ _ => hw w h j)).trans (le_sup' _ h)
  have he0 : v ∅ = 0 := by simp [he]
  have hmms : 0 ≤ LittleCharity.MMS.mms v n univ := by
    apply bundled_mms hn hm
    exact ⟨fun _ => ∅,fun _ => ⟨empty_subset _,he0.ge⟩,fun _ _ _ => by simp⟩
  rw [mul_comm,← le_div_iff₀ ha]
  unfold AnyPriceShare.Bidding.anyPriceDual
  simp only [Finset.powerset_univ,Finset.mem_univ,true_implies]
  apply csSup_le
  · refine ⟨v ∅, fun T => if T = ∅ then 1 else 0, by simp, ?_, ?_, ?_⟩
    · intro T; by_cases h : T = ∅ <;> simp [h]
    · intro T h; by_cases heq : T = ∅ <;> simp_all
    · intro j; simp
  · rintro z ⟨lam,hl,hp,hz,hload⟩
    rw [le_div_iff₀ ha,mul_comm]
    by_cases hz' : 0 < z
    · choose w hwin hmax using fun S => exists_mem_eq_sup' hW (fun w => ∑ e ∈ S,w e)
      let ws := fun S e => if h : 0<v S then w S e / v S else 0
      have hge (S) (hs : 0<lam S) : z ≤ v S := by
        by_contra! hf
        linarith [hz S hf]
      have hvS (S) (hs : 0<lam S) : 0<v S := hz'.trans_le (hge S hs)
      have C : Cert n univ v z := {
        w := lam, W := ws, pos := hp, total := hl, inside := fun S _ => subset_univ S,
        load := hload, wpos := fun S e => by dsimp [ws]; split <;> first | exact le_rfl | exact div_nonneg (hw _ (hwin S) _) (by positivity),
        unit := fun S hs => by simp only [ws,dif_pos (hvS S hs),← sum_div,← hmax,← he,div_self (hvS S hs).ne'],
        minor := fun S hs B _ => by
          simp only [ws,dif_pos (hvS S hs),← sum_div]
          have hb : 0 ≤ ∑ j ∈ B,w S j := sum_nonneg fun j _ => hw _ (hwin S) _
          have hle : z*(∑ j ∈ B,w S j)/v S ≤ ∑ j ∈ B,w S j :=
            (div_le_iff₀ (hvS S hs)).mpr (by nlinarith [mul_le_mul_of_nonneg_right (hge S hs) hb])
          rw [← mul_div_assoc]
          apply hle.trans
          rw [he B]
          exact le_sup' _ (hwin S) }
      exact bundled_mms hn hm (allocate n hn _ v z hz' C)
    · exact (mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hz')).trans hmms


