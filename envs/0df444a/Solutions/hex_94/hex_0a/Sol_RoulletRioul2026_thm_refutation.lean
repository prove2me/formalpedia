-- Prove2me | solution 1 for RoulletRioul2026.thm_refutation
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T03:30:04.119519+00:00
-- url     : https://prove2.me/submissions/78e9638f-d28b-48a7-8d17-4665a4aaa7d7

import Theorems.hex_7e.hex_48.Thm_RoulletRioul2026_prop_local_rep
import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib

open Real Set Filter Topology RoulletRioul2026
noncomputable section
namespace Ternary

lemma sum3 (f : ZMod 3 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 := by
  have e : (Finset.univ : Finset (ZMod 3)) = {0,1,2} := by decide
  rw [e]
  simp [show (1 : ZMod 3) ≠ 2 by decide, show (0 : ZMod 3) ≠ 2 by decide, add_assoc]

open Filter Topology
def p (x : ℝ) := (1+2*x)/3
def q (x : ℝ) := (1-x)/3
def f (x : ℝ) := (2/3)*(log (q x) - log (p x))

lemma dp (x : ℝ) : HasDerivAt p (2/3) x := by
  simpa [p] using! (((hasDerivAt_id' x).const_mul 2).const_add 1).div_const 3

lemma dq (x : ℝ) : HasDerivAt q (-1/3) x := by
  simpa [q] using! ((hasDerivAt_id' x).const_sub 1).div_const 3

abbrev V := ZMod 3 → ℝ
abbrev Prob (P : V) := P ∈ stdSimplex ℝ (ZMod 3)
lemma symLaw {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Prob (symDist t) := by
  constructor
  · intro j
    unfold symDist
    split <;> linarith [ht.1, ht.2]
  · rw [sum3]
    simp [symDist,show (2:ZMod 3) ≠ 0 by decide]
    ring

lemma evalH (t : ℝ) : ent (symDist t) =
    negMulLog ((1+2*t)/3) + negMulLog ((1-t)/3) + negMulLog ((1-t)/3) := by
  rw [ent,sum3]
  simp [symDist,show (2:ZMod 3) ≠ 0 by decide]

lemma unif : ent (symDist 0) = log 3 := by
  rw [evalH]
  simp [negMulLog_eq_neg]
  ring

lemma attain {x : ℝ} (h : x ∈ Icc 0 (log 3)) : ∃ p, Prob p ∧ ent p = x := by
  have hc : Continuous (fun t => ent (symDist t)) := by
    simp_rw [evalH]
    fun_prop
  have e : ent (symDist 1) = 0 := by rw [evalH]; norm_num [negMulLog_eq_neg]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show x ∈ Icc (ent (symDist 1)) (ent (symDist 0)) by rwa [e,unif])
  exact ⟨symDist t,symLaw ht,he⟩

lemma ep (x : ℝ) : phi3 x = negMulLog (p x) + negMulLog (q x) + negMulLog (q x) := evalH x
lemma cp : Continuous phi3 := by
  have e : phi3 = fun x => negMulLog (p x) + negMulLog (q x) + negMulLog (q x) := funext ep
  rw [e]
  unfold p q
  fun_prop

lemma pp {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < p x := by unfold p; linarith [hx.1]
lemma pq {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < q x := by unfold q; linarith [hx.2]

lemma dp3 {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : deriv phi3 x = f x := by
  have e : phi3 = fun x => negMulLog (p x) + negMulLog (q x) + negMulLog (q x) := funext ep
  have a := (hasDerivAt_negMulLog (pp hx).ne').comp x (dp x)
  have b := (hasDerivAt_negMulLog (pq hx).ne').comp x (dq x)
  rw [e]
  exact ((a.add b).add b).deriv.trans (by unfold f; ring)

lemma dn {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : deriv phi3 x < 0 := by
  rw [dp3 hx,f]
  exact mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr (log_lt_log (pq hx)
    (by unfold p q; linarith [hx.1])))

lemma anti3 : StrictAntiOn phi3 (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) cp.continuousOn
  rw [interior_Icc]
  exact fun _ hx => dn hx

lemma good : ∀ᶠ x in 𝓝 (0:ℝ), p x ≠ 0 ∧ q x ≠ 0 :=
  ((dp 0).continuousAt.eventually_ne (by norm_num [p])).and
    ((dq 0).continuousAt.eventually_ne (by norm_num [q]))

lemma ephi : deriv phi3 =ᶠ[𝓝 0] f := by
  have eq : phi3 = fun x => negMulLog (p x) + negMulLog (q x) + negMulLog (q x) := by
    funext x
    rw [phi3,ent,sum3]
    simp [symDist,p,q,show (2 : ZMod 3) ≠ 0 by decide]
  rw [eq]
  filter_upwards [good] with x hx
  have a := (hasDerivAt_negMulLog hx.1).comp x (dp x)
  have b := (hasDerivAt_negMulLog hx.2).comp x (dq x)
  exact ((a.add b).add b).deriv.trans (by unfold f; ring)

lemma af : AnalyticAt ℝ f 0 := by
  have hp : AnalyticAt ℝ p 0 := by unfold p; fun_prop
  have hq : AnalyticAt ℝ q 0 := by unfold q; fun_prop
  exact analyticAt_const.mul ((hq.log (by norm_num [q])).sub (hp.log (by norm_num [p])))

lemma df : deriv f =ᶠ[𝓝 0] fun x => 2/3 * ((-1/3) / q x - (2/3) / p x) := by
  filter_upwards [good] with x hx
  exact ((((dq x).log hx.2).sub ((dp x).log hx.1)).const_mul (2/3)).deriv

lemma first : deriv f 0 = -2 := by
  rw [df.eq_of_nhds]
  norm_num [p,q]

lemma second : deriv (deriv f) 0 = 2 := by
  rw [df.deriv_eq]
  have a := (hasDerivAt_const (0:ℝ) (-1/3:ℝ)).div (dq 0) (by norm_num [q])
  have b := (hasDerivAt_const (0:ℝ) (2/3:ℝ)).div (dp 0) (by norm_num [p])
  exact ((a.sub b).const_mul (2/3)).deriv.trans (by norm_num [p,q])

def g := dslope f 0

lemma ag : AnalyticAt ℝ g 0 := by
  obtain ⟨w,hw⟩ := af
  exact ⟨w.fslope,hw.has_fpower_series_dslope_fslope⟩

lemma g0 : g 0 = -2 := by rw [g,dslope_same,first]

lemma fac (x : ℝ) : x * g x = f x := by
  simpa [smul_eq_mul,g] using sub_smul_dslope_of_zero (f := f) (a := 0)
    (by norm_num [f,p,q]) x

lemma dg : deriv g 0 = 1 := by
  have e : deriv f =ᶠ[𝓝 0] fun x => g x + x * deriv g x := by
    filter_upwards [ag.eventually_analyticAt] with x hx
    have a := (hasDerivAt_id' x).mul hx.differentiableAt.hasDerivAt
    have b : (fun x : ℝ => x) * g = f := funext fac
    erw [b,one_mul] at a
    exact a.deriv
  have h := second
  rw [e.deriv_eq] at h
  have a := (ag.differentiableAt.hasDerivAt.add
    ((hasDerivAt_id' (0:ℝ)).mul ag.deriv.differentiableAt.hasDerivAt)).deriv
  erw [a] at h
  linarith

def extE := deriv f / g
lemma aeE : AnalyticAt ℝ extE 0 := af.deriv.div ag (by rw [g0]; norm_num)

lemma de : deriv extE 0 = -1/2 := by
  have a := (af.deriv.differentiableAt.hasDerivAt.div ag.differentiableAt.hasDerivAt
    (by rw [g0]; norm_num)).deriv
  rw [extE,a,second,first,g0,dg]
  norm_num

lemma agree : elasticity phi3 =ᶠ[𝓝[>] 0] extE := by
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds ephi,
    eventually_nhdsWithin_of_eventually_nhds ephi.deriv] with x hx h1 h2
  change 0 < x at hx
  change deriv phi3 x = f x at h1
  change deriv (deriv phi3) x = deriv f x at h2
  rw [elasticity,h1,h2,← fac x,extE,Pi.div_apply,mul_neg,neg_div_neg_eq,
    mul_div_mul_left _ _ hx.ne']

lemma dec : Tendsto (deriv (elasticity phi3)) (𝓝[>] 0) (𝓝 (-1 / 2)) ∧
      ∃ s₀ ∈ Ioc (0 : ℝ) 1, StrictAntiOn (elasticity phi3) (Ioo 0 s₀) := by
  have h : Tendsto (deriv extE) (𝓝[>] 0) (𝓝 (-1/2)) := by
    rw [← de]
    exact aeE.deriv.continuousAt.continuousWithinAt
  obtain ⟨b,hb,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp agree
  have heq : EqOn (elasticity phi3) extE (Ioo 0 b) := fun _ hx => he hx
  have ht : Tendsto (deriv (elasticity phi3)) (𝓝[>] 0) (𝓝 (-1/2)) := by
    apply h.congr'
    filter_upwards [Ioo_mem_nhdsGT hb] with x hx
    exact (heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)).deriv_eq.symm
  refine ⟨ht,?_⟩
  have hn : ∀ᶠ x in 𝓝[>] (0:ℝ), deriv (elasticity phi3) x < 0 := ht.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  refine ⟨min a 1, ⟨lt_min ha zero_lt_one,min_le_right _ _⟩,?_⟩
  have hh : ∀ x ∈ Ioo 0 (min a 1), deriv (elasticity phi3) x < 0 :=
    fun x hx => ha' ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun x hx => ?_) (fun x hx => hh x (interior_subset hx))
  exact (differentiableAt_of_deriv_ne_zero (hh x hx).ne).continuousAt.continuousWithinAt
end Ternary
namespace Pivot

abbrev J := Icc (0 : ℝ) 1
abbrev U := Ioo (0 : ℝ) 1
def inv (f : ℝ → ℝ) := Function.invFunOn f J
def curve (f : ℝ → ℝ) (r x : ℝ) := f (r * inv f x)
def ratio (f : ℝ → ℝ) (r t : ℝ) := r * deriv f (r*t) / deriv f t

structure Hyp (f : ℝ → ℝ) : Prop where
  c : ContinuousOn f J
  a : StrictAntiOn f J
  d : ∀ t ∈ U, DifferentiableAt ℝ (deriv f) t
  n : ∀ t ∈ U, deriv f t < 0

variable {f : ℝ → ℝ} {r t x : ℝ}

lemma inside (hr : r ∈ U) (ht : t ∈ U) : r*t ∈ U :=
  ⟨mul_pos hr.1 ht.1, (mul_lt_of_lt_one_left ht.1 hr.2).trans ht.2⟩

lemma back (h : Hyp f) (ht : t ∈ J) : inv f (f t) = t :=
  h.a.injOn.leftInvOn_invFunOn ht

lemma right (h : Hyp f) (hx : x ∈ Icc (f 1) (f 0)) :
    inv f x ∈ J ∧ f (inv f x) = x :=
  Function.invFunOn_pos (intermediate_value_Icc' zero_le_one h.c hx)

lemma ic (h : Hyp f) : ContinuousOn (inv f) (Icc (f 1) (f 0)) := by
  rw [continuousOn_iff_isClosed]
  intro s hs
  refine ⟨f '' (J ∩ s), (isCompact_Icc.inter_right hs).image_of_continuousOn
    (h.c.mono inter_subset_left) |>.isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨⟨inv f y,⟨(right h h2).1,h1⟩,(right h h2).2⟩,h2⟩
  · rintro ⟨⟨a,⟨ha,hs'⟩,rfl⟩,hy⟩
    exact ⟨show inv f (f a) ∈ s by rwa [back h ha],hy⟩

lemma interior_inv (h : Hyp f) (hx : x ∈ Ioo (f 1) (f 0)) : inv f x ∈ U := by
  obtain ⟨ha,hb⟩ := right h (Ioo_subset_Icc_self hx)
  exact ⟨ha.1.lt_of_ne fun e => hx.2.ne (hb.symm.trans (congrArg f e.symm)),
    ha.2.lt_of_ne fun e => hx.1.ne ((congrArg f e.symm).trans hb)⟩

lemma interior_f (h : Hyp f) (ht : t ∈ U) : f t ∈ Ioo (f 1) (f 0) :=
  ⟨h.a (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr zero_le_one) ht.2,
    h.a (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self ht) ht.1⟩

lemma cc (h : Hyp f) (hr : r ∈ U) : ContinuousOn (curve f r) (Icc (f 1) (f 0)) := by
  apply h.c.comp (continuousOn_const.mul (ic h))
  intro y hy
  have hy' := (right h hy).1
  exact ⟨mul_nonneg hr.1.le hy'.1,(mul_le_of_le_one_left hy'.1 hr.2.le).trans hy'.2⟩

lemma dc (h : Hyp f) (hr : r ∈ U) (hx : x ∈ Ioo (f 1) (f 0)) :
    HasDerivAt (curve f r) (ratio f r (inv f x)) x := by
  have t := interior_inv h hx
  have a := h.n _ t
  have b := h.n _ (inside hr t)
  have i := HasDerivAt.of_local_left_inverse ((ic h).continuousAt (Icc_mem_nhds hx.1 hx.2))
    (differentiableAt_of_deriv_ne_zero a.ne).hasDerivAt a.ne
    (by filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using (right h hy).2)
  have d := (differentiableAt_of_deriv_ne_zero b.ne).hasDerivAt.comp x (i.const_mul r)
  convert d using 1 <;> try rfl
  unfold ratio
  ring

lemma rp (h : Hyp f) (hr : r ∈ U) (ht : t ∈ U) : 0 < ratio f r t / t :=
  div_pos (div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hr.1 (h.n _ (inside hr ht)))
    (h.n _ ht)) ht.1

lemma dr (h : Hyp f) (hr : r ∈ U) (ht : t ∈ U) :
    HasDerivAt (ratio f r) (ratio f r t / t * (elasticity f (r*t) - elasticity f t)) t := by
  have a := (h.n _ ht).ne
  have b := (h.n _ (inside hr ht)).ne
  have c := ht.1.ne'
  have da := (h.d _ ht).hasDerivAt
  have db := (h.d _ (inside hr ht)).hasDerivAt
  have de := ((db.comp t ((hasDerivAt_id' t).const_mul r)).const_mul r).div da a
  convert de using 1 <;> try rfl
  unfold elasticity ratio
  simp only [Function.comp_apply]
  field_simp

lemma posord (h : Hyp f) (hr : r ∈ U) (ht : t ∈ U) :
    deriv (ratio f r) t ≤ 0 ↔ elasticity f (r*t) ≤ elasticity f t := by
  rw [(dr h hr ht).deriv,← mul_zero (ratio f r t / t), mul_le_mul_iff_right₀ (rp h hr ht),sub_nonpos]

lemma negord (h : Hyp f) (hr : r ∈ U) (ht : t ∈ U) :
    deriv (ratio f r) t < 0 ↔ elasticity f (r*t) < elasticity f t := by
  rw [(dr h hr ht).deriv,← mul_zero (ratio f r t / t), mul_lt_mul_iff_right₀ (rp h hr ht),sub_neg]

lemma rev (h : Hyp f) {y : ℝ} (hx : x ∈ Ioo (f 1) (f 0)) (hy : y ∈ Ioo (f 1) (f 0)) :
    (x ≤ y ↔ inv f y ≤ inv f x) ∧ (x < y ↔ inv f y < inv f x) := by
  obtain ⟨a,b⟩ := right h (Ioo_subset_Icc_self hx)
  obtain ⟨c,d⟩ := right h (Ioo_subset_Icc_self hy)
  simpa only [b,d] using And.intro (h.a.le_iff_ge a c) (h.a.lt_iff_gt a c)

open Ternary
lemma hyp : Hyp phi3 := by
  refine ⟨cp.continuousOn, anti3, ?_, fun _ hx => dn hx⟩
  intro t ht
  have h : deriv phi3 =ᶠ[𝓝 t] Ternary.f := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using dp3 hu
  have df := ((((dq t).log (pq ht).ne').sub ((dp t).log (pp ht).ne')).const_mul (2/3)).differentiableAt
  exact (show DifferentiableAt ℝ Ternary.f t from df).congr_of_eventuallyEq h

lemma curv {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (hd : StrictAntiOn (elasticity phi3) (Ioo 0 s))
    (hr : r ∈ U) : StrictConcaveOn ℝ (Ioo (phi3 s) (log 3)) (curve phi3 r) := by
  have sub : Ioo 0 s ⊆ U := fun _ hu => ⟨hu.1,hu.2.trans_le hs.2⟩
  have a : StrictMonoOn (ratio phi3 r) (Ioo 0 s) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun _ ht => (dr hyp hr (sub ht)).continuousAt.continuousWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    have l := mul_lt_of_lt_one_left ht'.1 hr.2
    rw [(dr hyp hr (sub ht')).deriv]
    exact mul_pos (rp hyp hr (sub ht')) (sub_pos.mpr (hd
      ⟨mul_pos hr.1 ht'.1, l.trans ht'.2⟩ ht' l))
  have mem : s ∈ J := ⟨hs.1.le,hs.2⟩
  have sub' : Ioo (phi3 s) (log 3) ⊆ Ioo (phi3 1) (phi3 0) := by
    intro y hy
    exact ⟨(anti3.antitoneOn mem (right_mem_Icc.mpr zero_le_one) hs.2).trans_lt hy.1,
      hy.2.trans_eq unif.symm⟩
  have small : MapsTo (inv phi3) (Ioo (phi3 s) (log 3)) (Ioo 0 s) := by
    intro y hy
    obtain ⟨ht,he⟩ := right hyp (Ioo_subset_Icc_self (sub' hy))
    exact ⟨(interior_inv hyp (sub' hy)).1,(anti3.lt_iff_gt mem ht).mp (hy.1.trans_eq he.symm)⟩
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo _ _)
    ((cc hyp hr).mono (sub'.trans Ioo_subset_Icc_self))
  rw [interior_Ioo]
  intro x hx y hy hxy
  rw [(dc hyp hr (sub' hx)).deriv,(dc hyp hr (sub' hy)).deriv]
  exact a (small hy) (small hx) ((rev hyp (sub' hx) (sub' hy)).2.mp hxy)

end Pivot
open Pivot Ternary

theorem solution :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ y ∈ Ioo (log 3 - η₀) (log 3),
      StrictConcaveOn ℝ (Ioo (log 3 - η₀) (log 3)) (fun x => minOutEnt (ZMod 3) x y) := by
  obtain ⟨δ,hδ,H⟩ := prop_local_rep
  obtain ⟨s,hs,hd⟩ := dec.2
  have h : phi3 s < log 3 :=
    (anti3 (left_mem_Icc.mpr zero_le_one) ⟨hs.1.le,hs.2⟩ hs.1).trans_eq unif
  let ε := min δ (log 3 - phi3 s)
  refine ⟨ε,lt_min hδ (sub_pos.mpr h),?_⟩
  have sub : Ioo (log 3 - ε) (log 3) ⊆ Ioo (phi3 s) (log 3) :=
    fun x hx => ⟨by linarith [hx.1, show ε ≤ log 3 - phi3 s from min_le_right _ _],hx.2⟩
  have dom : Ioo (log 3 - ε) (log 3) ⊆ Ioo (log 3 - δ) (log 3) :=
    fun x hx => ⟨by linarith [hx.1, show ε ≤ δ from min_le_left _ _],hx.2⟩
  intro y hy
  have h1 := anti3.antitoneOn (show s ∈ J from ⟨hs.1.le,hs.2⟩) (right_mem_Icc.mpr zero_le_one) hs.2
  have hr : phi3inv y ∈ U := interior_inv hyp ⟨h1.trans_lt (sub hy).1,hy.2.trans_eq unif.symm⟩
  refine ((curv hs hd hr).subset sub (convex_Ioo _ _)).congr ?_
  intro x hx
  change curve phi3 (phi3inv y) x = minOutEnt (ZMod 3) x y
  rw [H x (dom hx) y (dom hy),mul_comm]
  rfl

end
