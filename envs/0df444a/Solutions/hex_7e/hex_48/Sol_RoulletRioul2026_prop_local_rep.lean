-- Prove2me | solution 1 for RoulletRioul2026.prop_local_rep
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T03:31:49.405303+00:00
-- url     : https://prove2.me/submissions/bcec644b-ec4c-400a-ae76-0f6ef813babe

import Theorems.hex_fc.hex_4e.Thm_RoulletRioul2026_thm_phase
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

variable {P Q : V}

lemma coords (P Q : V) :
    conv P Q 0 = P 0 * Q 0 + P 1 * Q 2 + P 2 * Q 1 ∧
    conv P Q 1 = P 0 * Q 1 + P 1 * Q 0 + P 2 * Q 2 ∧
    conv P Q 2 = P 0 * Q 2 + P 1 * Q 1 + P 2 * Q 0 := by
  simp only [conv, sum3, sub_zero, sub_self,
    show (0:ZMod 3) - 1 = 2 by decide, show (0:ZMod 3) - 2 = 1 by decide,
    show (1:ZMod 3) - 2 = 2 by decide, show (2:ZMod 3) - 1 = 1 by decide, and_self]

lemma third (h : Prob P) : P 2 = 1 - P 0 - P 1 := by
  have e : ∑ j, P j = 1 := h.2
  rw [sum3] at e
  linarith

lemma law (h : Prob P) (k : Prob Q) : Prob (conv P Q) := by
  refine ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (h.1 i) (k.1 _), ?_⟩
  rw [sum3,(coords P Q).1,(coords P Q).2.1,(coords P Q).2.2,third h,third k]
  ring

lemma upper (h : Prob P) (k : Prob Q) :
    minOutEnt (ZMod 3) (ent P) (ent Q) ≤ ent (conv P Q) := by
  unfold minOutEnt
  refine csInf_le ?_ ⟨P,h,Q,k,rfl,rfl,rfl⟩
  refine ⟨0, ?_⟩
  rintro z ⟨p,hp,q,hq,_,_,rfl⟩
  have u := law hp hq
  exact Finset.sum_nonneg fun j _ => negMulLog_nonneg (u.1 j) (stdSimplex.le_one ⟨_,u⟩ j)

lemma vals (a t : ℝ) :
    cosPert a t 0 = a * cos t ∧
    cosPert a t 1 = -(a * cos t)/2 - √3 / 2 * (a * sin t) ∧
    cosPert a t 2 = -(a * cos t)/2 + √3 / 2 * (a * sin t) := by
  have v : (2 : ZMod 3).val = 2 := by decide
  have c : cos (2 * π / 3) = -(1/2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  have s : sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  simp only [cosPert, ZMod.val_zero, ZMod.val_one, v, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, mul_zero, zero_div, zero_add, mul_one]
  refine ⟨trivial, ?_, ?_⟩
  · rw [cos_add, c, s]; ring
  · rw [show 2 * π * 2 / 3 = 2 * π - 2 * π / 3 by ring, cos_add, cos_two_pi_sub,
        sin_two_pi_sub, c, s]
    ring

lemma attains {x y : ℝ} (hx : x ∈ Icc 0 (log 3)) (hy : y ∈ Icc 0 (log 3)) :
    ∃ P Q : V, Prob P ∧ Prob Q ∧ ent P = x ∧ ent Q = y ∧ ent (conv P Q) = minOutEnt (ZMod 3) x y := by
  let D := fun a : ℝ => stdSimplex ℝ (ZMod 3) ∩ {v : V | ent v = a}
  have e : Continuous (ent (G := ZMod 3)) := by
    unfold ent
    fun_prop
  have c : ∀ a, IsCompact (D a) := fun a =>
    (isCompact_stdSimplex ℝ (ZMod 3)).inter_right (isClosed_eq e continuous_const)
  obtain ⟨p,hp,ep⟩ := attain hx
  obtain ⟨q,hq,eq⟩ := attain hy
  have n : (D x ×ˢ D y).Nonempty := ⟨(p,q),⟨hp,ep⟩,⟨hq,eq⟩⟩
  have hc : Continuous (fun z : V × V => ent (conv z.1 z.2)) := by
    apply e.comp
    unfold conv
    fun_prop
  obtain ⟨⟨u,v⟩,⟨⟨hu,hx'⟩,⟨hv,hy'⟩⟩,hm⟩ :=
    ((c x).prod (c y)).exists_isMinOn n hc.continuousOn
  change ent u = x at hx'
  change ent v = y at hy'
  refine ⟨u,v,hu,hv,hx',hy',le_antisymm ?_ ?_⟩
  · apply le_csInf
    · exact ⟨ent (conv p q),p,hp,q,hq,ep,eq,rfl⟩
    · rintro z ⟨a,ha,b,hb,h1,h2,rfl⟩
      exact hm (show (a,b) ∈ D x ×ˢ D y from ⟨⟨ha,h1⟩,⟨hb,h2⟩⟩)
  · rw [← hx',← hy']
    exact upper hu hv

def shift (c : ZMod 3) (P : V) : V := fun j => P (c+j)
lemma shift_ent (c : ZMod 3) (P : V) : ent (shift c P) = ent P :=
  Equiv.sum_comp (Equiv.addLeft c) (fun j => negMulLog (P j))

lemma shift_conv (a b : ZMod 3) (P Q : V) :
    conv (shift a P) (shift b Q) = shift (a+b) (conv P Q) := by
  funext j
  simp only [conv,shift]
  rw [← Equiv.sum_comp (Equiv.addLeft a) (fun i => P i * Q (a + b + j - i))]
  apply Finset.sum_congr rfl
  intro i _
  change P (a+i) * Q (b+(j-i)) = P (a+i) * Q (a+b+j-(a+i))
  rw [show a+b+j-(a+i) = b+(j-i) by abel]

lemma cv_sym (t u : ℝ) : conv (symDist t) (symDist u) = symDist (t*u) := by
  funext i
  have d : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases d i with rfl|rfl|rfl <;>
    simp only [(coords _ _).1,(coords _ _).2.1,(coords _ _).2.2] <;>
    simp [symDist,show (2:ZMod 3) ≠ 0 by decide] <;> ring

lemma coord (a : ℝ) (c : ℤ) :
    unif3 + cosPert a (2*π*c/3) = shift c (symDist (3*a/2)) := by
  have base : unif3 + cosPert a 0 = symDist (3*a/2) := by
    funext i
    have d : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases d i with rfl|rfl|rfl <;>
      simp [unif3,(vals a 0).1,(vals a 0).2.1,(vals a 0).2.2,
        symDist,show (2:ZMod 3) ≠ 0 by decide] <;> ring
  rw [← base]
  funext j
  let k := (c : ZMod 3) + j
  have he : ((k.val : ℤ) : ZMod 3) = ((c + (j.val : ℤ) : ℤ) : ZMod 3) := by
    simp [k]
  obtain ⟨m,hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hn : (c:ℝ) + j.val - k.val = 3*(m:ℝ) := by exact_mod_cast hm
  change 1/3+a*cos (2*π*j.val/3+2*π*c/3) = 1/3+a*cos (2*π*k.val/3+0)
  rw [show 2*π*(j.val:ℝ)/3+2*π*c/3 = 2*π*k.val/3 + m*(2*π) by
        linear_combination 2*π/3 * hn,cos_add_int_mul_two_pi,add_zero]

lemma polar (x y : ℝ) (hne : x = 0 → y = 0 → False) :
    ∃ a t : ℝ, 0 < a ∧ t ∈ Ico 0 (2 * π) ∧ a * cos t = x ∧ a * sin t = y := by
  let z : ℂ := ⟨x,y⟩
  have hz : z ≠ 0 := fun h => hne (congrArg Complex.re h) (congrArg Complex.im h)
  have hc : ‖z‖ * cos z.arg = x := Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * sin z.arg = y := Complex.norm_mul_sin_arg z
  by_cases h : 0 ≤ z.arg
  · exact ⟨‖z‖, z.arg, norm_pos_iff.mpr hz, ⟨h, by linarith [Complex.arg_le_pi z, pi_pos]⟩,hc,hs⟩
  · refine ⟨‖z‖, z.arg + 2 * π, norm_pos_iff.mpr hz, ⟨by linarith [Complex.neg_pi_lt_arg z, pi_pos], by linarith⟩, ?_, ?_⟩
    · rwa [cos_add_two_pi]
    · rwa [sin_add_two_pi]

lemma uniq {a b t u : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Ico 0 (2 * π))
    (hu : u ∈ Ico 0 (2 * π)) (he : cosPert a t = cosPert b u) : (a,t) = (b,u) := by
  have x := congrFun he 0
  have y := congrFun he 1
  rw [(vals a t).1,(vals b u).1] at x
  rw [(vals a t).2.1,(vals b u).2.1,x] at y
  have w : a * sin t = b * sin u :=
    mul_left_cancel₀ (show √3 / 2 ≠ 0 by positivity) (by linarith)
  have norm : ∀ r v : ℝ, (r*cos v)^2 + (r*sin v)^2 = r^2 := by
    intro r v
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
  have e := norm a t
  rw [x,w,norm] at e
  have ab : a = b := by nlinarith
  subst b
  have hc := mul_left_cancel₀ ha.ne' x
  have hs := mul_left_cancel₀ ha.ne' w
  have h : cos (t-u) = 1 := by
    rw [cos_sub,hc,hs,← sq,← sq,cos_sq_add_sin_sq]
  have d := (cos_eq_one_iff_of_lt_of_lt (x := t-u)
    (by linarith [ht.1,hu.2]) (by linarith [ht.2,hu.1])).mp h
  rw [sub_eq_zero.mp d]

lemma polar_form (ε : ZMod 3 → ℝ) (hsum : ∑ j, ε j = 0) (hne : ε ≠ 0) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ p.2 ∈ Ico 0 (2 * π) ∧ ε = cosPert p.1 p.2 := by
  rw [sum3] at hsum
  have hs : 0 < √3 := by positivity
  have cases3 : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  obtain ⟨a,t,ha,ht,hx,hy⟩ := polar (ε 0) ((ε 2 - ε 1) / √3) (by
    intro hz h
    have e := (div_eq_zero_iff.mp h).resolve_right hs.ne'
    apply hne
    funext j
    rcases cases3 j with rfl|rfl|rfl <;> simp only [Pi.zero_apply] <;> linarith)
  have he : ε = cosPert a t := by
    have hh := (eq_div_iff hs.ne').mp hy
    funext j
    rcases cases3 j with rfl|rfl|rfl
    · rw [(vals a t).1,hx]
    · rw [(vals a t).2.1,hx]; linarith
    · rw [(vals a t).2.2,hx]; linarith
  refine ⟨(a,t), ⟨ha,ht,he⟩, ?_⟩
  rintro ⟨b,u⟩ ⟨hb,hu,hb'⟩
  exact uniq hb ha hu ht (hb'.symm.trans he)

def Phased (P : V) := ∀ A θ : ℝ, 0 < A → P = unif3 + cosPert A θ → ∃ c : ℤ, θ = 2 * π * c / 3

lemma identify (hp : Prob P) (hl : ent P < log 3) (ph : Phased P) :
    ∃ c : ZMod 3, P = shift c (symDist (phi3inv (ent P))) := by
  have su : ∑ i, (P - unif3) i = 0 := by
    have hs : ∑ j, P j = 1 := hp.2
    simp only [Pi.sub_apply,unif3,Finset.sum_sub_distrib,hs]
    norm_num [ZMod.card]
  have hn : P - unif3 ≠ 0 := by
    intro h
    have he : unif3 = symDist 0 := by funext i; simp [unif3,symDist]
    rw [sub_eq_zero.mp h,he,unif] at hl
    exact lt_irrefl _ hl
  obtain ⟨⟨a,t⟩,⟨ha,_,e⟩,_⟩ := polar_form _ su hn
  have eq : P = unif3 + cosPert a t := (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)
  obtain ⟨c,rfl⟩ := ph a t ha eq
  rw [coord] at eq
  have h := hp.1 (1-(c:ZMod 3))
  rw [eq,shift,show (c:ZMod 3)+(1-c) = 1 by abel,symDist,if_neg one_ne_zero] at h
  change 0 < a at ha
  have mem : 3*a/2 ∈ Icc (0:ℝ) 1 := ⟨by positivity,by linarith⟩
  have hE : ent P = phi3 (3*a/2) := by rw [eq,shift_ent]; rfl
  refine ⟨c,?_⟩
  rw [hE,phi3inv,anti3.injOn.leftInvOn_invFunOn mem]
  exact eq
end Ternary
open Ternary

theorem solution :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x ∈ Ioo (log 3 - ε₀) (log 3), ∀ y ∈ Ioo (log 3 - ε₀) (log 3),
      minOutEnt (ZMod 3) x y = phi3 (phi3inv x * phi3inv y) := by
  obtain ⟨δ,hδ,h⟩ := thm_phase
  refine ⟨min δ (log 3),lt_min hδ (log_pos (by norm_num)),?_⟩
  have sub : Ioo (log 3 - min δ (log 3)) (log 3) ⊆ Ioo (log 3 - δ) (log 3) :=
    fun _ hx => ⟨by linarith [hx.1,min_le_left δ (log 3)],hx.2⟩
  have dom : Ioo (log 3 - min δ (log 3)) (log 3) ⊆ Icc 0 (log 3) :=
    fun _ hx => ⟨by linarith [hx.1,min_le_right δ (log 3)],hx.2.le⟩
  intro x hx y hy
  obtain ⟨P,Q,hp,hq,ex,ey,em⟩ := attains (dom hx) (dom hy)
  obtain ⟨p,q⟩ := h x (sub hx) y (sub hy) P hp Q hq ex ey em
  obtain ⟨a,ha⟩ := identify hp (ex.trans_lt hx.2) p
  obtain ⟨b,hb⟩ := identify hq (ey.trans_lt hy.2) q
  rw [ex] at ha
  rw [ey] at hb
  rw [← em,ha,hb,shift_conv,cv_sym,shift_ent]
  rfl

end
