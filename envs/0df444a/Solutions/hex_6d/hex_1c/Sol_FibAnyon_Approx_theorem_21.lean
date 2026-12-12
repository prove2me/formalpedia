-- Prove2me | solution 1 for FibAnyon.Approx.theorem_21
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T14:24:35.540473+00:00
-- url     : https://prove2.me/submissions/fb64c5e6-9528-43ad-9a47-a36cdf84982c

import Mathlib
import Theorems.hex_23.hex_b5.Thm_FibAnyon_Approx_proposition_4
import Theorems.hex_11.hex_33.Thm_FibAnyon_Approx_lemma_18
import Theorems.hex_fe.hex_b3.Thm_FibAnyon_Approx_distance_display
open FibAnyon.Approx
open scoped ComplexConjugate
namespace FSyn
noncomputable section

lemma τb : 0.618 < tau ∧ tau < 0.619 := by
  unfold tau
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
lemma gb : 1.618 < gold ∧ gold < 1.619 := by unfold gold; exact
    ⟨by have h := τb.1; unfold tau at h; linarith,
     by have h := τb.2; unfold tau at h; linarith⟩
lemma gtau : gold = tau+1 := by unfold gold tau; ring
lemma tausq : tau^2+tau = 1 := by
  unfold tau; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
lemma gs : gold^2 = gold + 1 := by rw [gtau]; nlinarith [tausq]
lemma gτ : gold*tau = 1 := by rw [gtau]; nlinarith [tausq]
lemma wf : w10 ^ 5 = -1 := by
  rw [w10, ← Complex.exp_nat_mul, show ((5:ℕ):ℂ) * (Real.pi * Complex.I / 5) =
    Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
lemma wn : w10 ≠ 0 := Complex.exp_ne_zero _
lemma we : w10 = Complex.exp (((Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
  unfold w10; congr 1; push_cast; ring
lemma wu : ‖w10‖ = 1 := by rw [we,Complex.norm_exp_ofReal_mul_I]
lemma w4 : w10^4 = -1 + w10 - w10^2 + w10^3 := by
  have hh : w10 + 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    rw [we, Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_five] at hr
    simp only [Complex.one_re, Complex.zero_re] at hr
    linarith [Real.sqrt_nonneg 5]
  apply mul_right_cancel₀ hh
  linear_combination wf
lemma wc : conj w10 = -w10^4 := by
  apply mul_left_cancel₀ wn
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, wu]
  push_cast
  linear_combination wf
lemma wc2 : conj w10 ^ 2 = -w10^3 := by
  rw [wc,neg_sq,← pow_mul,show 4*2=5+3 by decide,pow_add,wf,neg_one_mul]
lemma wc3 : conj w10 ^ 3 = -w10^2 := by
  rw [pow_succ,wc2,wc,neg_mul_neg,← pow_add,show 3+4=5+2 by decide,pow_add,wf,neg_one_mul]

lemma period (k d : ℤ) : w10 ^ (k + 10*d) = w10 ^ k := by
  have h : w10 ^ (10 : ℤ) = 1 := by
    rw [zpow_ofNat,show 10=5*2 by decide,pow_mul,wf]; norm_num
  rw [zpow_add₀ wn, zpow_mul,h,one_zpow,mul_one]
lemma wmod (k : ℤ) : w10 ^ (k%10).toNat = w10 ^ k := by
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  exact (period (k%10) (k/10)).symm.trans (by rw [Int.emod_add_mul_ediv])

def B (z : ZOmega) := z.bullet.toC

lemma aeZ (x y : ZOmega) : x + y = ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩ := rfl
lemma seZ (x y : ZOmega) : x - y = ⟨x.a + -y.a,x.b + -y.b,x.c + -y.c,x.d + -y.d⟩ := rfl
lemma meZ (x y : ZOmega) : x*y = (
  let r0 := x.a*y.a
  let r1 := x.a*y.b+x.b*y.a
  let r2 := x.a*y.c+x.b*y.b+x.c*y.a
  let r3 := x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a
  let r4 := x.b*y.d+x.c*y.c+x.d*y.b
  let r5 := x.c*y.d+x.d*y.c
  let r6 := x.d*y.d
  ⟨r0-r4-r5, r1+r4-r6, r2-r4, r3+r4⟩) := rfl
@[simp] lemma addC (x y : ZOmega) : (x+y).toC = x.toC+y.toC := by
  change (ZOmega.mk _ _ _ _).toC = _
  simp [ZOmega.toC]; ring
@[simp] lemma subC (x y : ZOmega) : (x-y).toC = x.toC-y.toC := by
  rw [seZ]; simp [ZOmega.toC]; ring
@[simp] lemma mulC (x y : ZOmega) : (x*y).toC = x.toC*y.toC := by
  change (ZOmega.mk _ _ _ _).toC = _
  simp only [ZOmega.toC]
  push_cast
  linear_combination -(x.b*y.d+x.c*y.c+x.d*y.b:ℂ)*w4 -
    ((x.c*y.d+x.d*y.c:ℂ)+(x.d*y.d:ℂ)*w10)*wf
@[simp] lemma cjC (x : ZOmega) : x.conj.toC = conj x.toC := by
  simp only [ZOmega.conj,ZOmega.toC,map_add,map_mul,map_pow,map_intCast]
  push_cast
  rw [wc3,wc2,wc,w4]
  ring

@[simp] lemma addB (x y : ZOmega) : B (x+y) = B x + B y := by
  have h : (x+y).bullet = x.bullet + y.bullet := by
    ext <;> simp only [aeZ,seZ,meZ,ZOmega.bullet] <;> ring
  rw [B,h,addC];rfl
@[simp] lemma subB (x y : ZOmega) : B (x-y) = B x - B y := by
  have h : (x-y).bullet = x.bullet - y.bullet := by
    ext <;> simp only [aeZ,seZ,meZ,ZOmega.bullet] <;> ring
  rw [B,h,subC];rfl
@[simp] lemma mulB (x y : ZOmega) : B (x*y) = B x * B y := by
  have h : (x*y).bullet = x.bullet * y.bullet := by
    ext <;> simp only [aeZ,seZ,meZ,ZOmega.bullet] <;> ring
  rw [B,h,mulC];rfl
@[simp] lemma cjB (x : ZOmega) : B x.conj = conj (B x) := by
  have h : x.conj.bullet = x.bullet.conj := by
    ext <;> simp [ZOmega.bullet,ZOmega.conj] <;> ring
  rw [B,h,cjC];rfl

@[simp] lemma wC : ZOmega.w.toC = w10 := by simp [ZOmega.toC,ZOmega.w]
@[simp] lemma wB : B ZOmega.w = w10^3 := by simp [B,ZOmega.toC,ZOmega.w,ZOmega.bullet]
@[simp] lemma pc (x : ZOmega) (n : ℕ) : (x.pow n).toC = x.toC^n := by
  induction n with
  | zero => change (ZOmega.mk 1 0 0 0).toC = _; simp [ZOmega.toC]
  | succ n ih => rw [ZOmega.pow,mulC,ih,pow_succ']
@[simp] lemma pb (x : ZOmega) (n : ℕ) : B (x.pow n) = B x^n := by
  induction n with
  | zero => change B (ZOmega.mk 1 0 0 0) = _; simp [B,ZOmega.bullet,ZOmega.toC]
  | succ n ih => rw [ZOmega.pow,mulB,ih,pow_succ']
@[simp] lemma wpC (k : ℤ) : (ZOmega.wpow k).toC = w10 ^ k := by rw [ZOmega.wpow,pc,wC,wmod]
@[simp] lemma wpB (k : ℤ) : B (ZOmega.wpow k) = (w10 ^ k)^3 := by
  rw [ZOmega.wpow,pb,wB,← pow_mul,mul_comm,pow_mul,wmod]
lemma sumwc : w10 + conj w10 = (gold : ℂ) := by
  rw [Complex.add_conj,we,Complex.exp_ofReal_mul_I_re,Real.cos_pi_div_five,gold]
  push_cast; ring
@[simp] lemma tc : ZOmega.tauZ.toC = (tau : ℂ) := by
  have h := sumwc
  rw [wc,w4,gtau] at h
  push_cast at h
  simp [ZOmega.tauZ,ZOmega.toC]
  linear_combination h
@[simp] lemma gc : ZOmega.goldZ.toC = (gold : ℂ) := by
  rw [sumwc.symm,wc,w4];simp [ZOmega.goldZ,ZOmega.toC];ring
@[simp] lemma tb : B ZOmega.tauZ = -(gold : ℂ) := by
  rw [sumwc.symm,wc,w4];simp [B,ZOmega.bullet,ZOmega.tauZ,ZOmega.toC];ring
@[simp] lemma bg : B ZOmega.goldZ = -(tau : ℂ) := by
  have h := tb
  rw [gtau] at h
  simp [B,ZOmega.bullet,ZOmega.tauZ,ZOmega.toC] at h
  simp [B,ZOmega.bullet,ZOmega.goldZ,ZOmega.toC]
  linear_combination h
end
end FSyn
open FibAnyon.Approx
open scoped ComplexConjugate
namespace FSyn
noncomputable section
def Valid (u v : ZOmega) := IsExact u v ∧ ‖B u‖^2 - gold * ‖B v‖^2 = 1
def nextV (u v : ZOmega) (j : ℕ) := u - ZOmega.tauZ * (ZOmega.wpow j * v)

lemma normR (x : ℂ) (d : ℝ) : ‖(d:ℂ)*x‖^2 = d^2 * ‖x‖^2 := by
  rw [norm_mul,Complex.norm_real, Real.norm_eq_abs,mul_pow,sq_abs]

lemma combine (x y : ℂ) (d : ℝ) (hd : d^2+d=1) :
    ‖(d:ℂ)*(x+y)‖^2 + d * ‖x - (d:ℂ)*y‖^2 = ‖x‖^2 + d*‖y‖^2 := by
  rw [normR,Complex.sq_norm,Complex.normSq_add,Complex.sq_norm,Complex.normSq_sub,
    Complex.normSq_eq_norm_sq ((d:ℂ)*y),normR,Complex.normSq_eq_norm_sq x,
    Complex.normSq_eq_norm_sq y,map_mul,Complex.conj_ofReal,
    show x * ((d:ℂ) * conj y) = (d:ℂ) * (x * conj y) by ring,Complex.re_ofReal_mul]
  linear_combination (‖x‖^2 + d*‖y‖^2)*hd

lemma keep {u v : ZOmega} (h : Valid u v) (j : ℕ) :
    Valid (synthNextU u v j) (nextV u v j) := by
  obtain ⟨h1,h2⟩ := h
  constructor
  · unfold synthNextU nextV IsExact
    simp only [mulC,addC,subC,tc,wpC]
    rw [combine _ _ tau tausq, norm_mul, norm_zpow,wu,one_zpow,one_mul]
    exact h1
  · unfold synthNextU nextV
    simp only [mulB,addB,subB,tb,wpB]
    have he := combine (B u) ((w10^(j:ℤ))^3*B v) (-gold) (by nlinarith [gs])
    rw [norm_mul ((w10^(j:ℤ))^3), norm_pow,norm_zpow,wu,one_zpow,one_pow,one_mul,
      Complex.ofReal_neg,neg_mul gold, ← sub_eq_add_neg,neg_mul gold,← sub_eq_add_neg] at he
    exact he.trans h2

lemma posG {u v : ZOmega} (h : Valid u v) : 2 ≤ gaussG u := by
  rcases (proposition_4 u).2.2.2.1 with h0|h2|h3
  · have hh : 1 ≤ ‖B u‖^2 := by
      linarith [h.2,mul_nonneg (show 0 ≤ gold by linarith [gb.1]) (sq_nonneg ‖B v‖)]
    change ‖u.toC‖^2 + ‖B u‖^2 = 0 at h0
    nlinarith [sq_nonneg ‖u.toC‖]
  · exact h2.ge
  · linarith

lemma leunit {u v : ZOmega} (h : Valid u v) : ‖u.toC‖^2 ≤ 1 := by
  have h1 : ‖u.toC‖^2 + tau * ‖v.toC‖^2 = 1 := h.1
  linarith [mul_nonneg (show 0 ≤ tau by linarith [τb.1]) (sq_nonneg ‖v.toC‖)]

lemma align (z : ℂ) : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 10 ∧
    ((w10^(j:ℤ))^3 * z).re ≤ -(0.95 : ℝ)*‖z‖ := by
  let a := (Real.pi - z.arg)/(Real.pi/5)
  let k := round a
  let j := ((7*k-1)%10).toNat + 1
  refine ⟨j, by unfold j; omega, by unfold j; omega, ?_⟩
  have hw : (w10^(j:ℤ))^3 = w10^k := by
    rw [← zpow_natCast, ← zpow_mul]
    convert period k (2*k-3*((7*k-1)/10)) using 2
    unfold j; omega
  let d := z.arg + k*(Real.pi/5) - Real.pi
  have he : w10^k * z = (‖z‖:ℂ) * Complex.exp (((Real.pi + d : ℝ):ℂ)*Complex.I) := by
    calc
      _ = w10^k * ((‖z‖:ℂ)*Complex.exp ((z.arg:ℂ)*Complex.I)) := by rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by
        rw [we,← Complex.exp_int_mul,mul_left_comm,← Complex.exp_add]
        unfold d
        push_cast
        ring_nf
  have hp := Real.pi_pos
  have hd : |d| ≤ Real.pi/5/2 := by
    have hr := mul_le_mul_of_nonneg_right (abs_sub_round a) (show 0 ≤ Real.pi/5 by positivity)
    have hd' : d = -((a - k)*(Real.pi/5)) := by
      unfold d a; rw [sub_mul,div_mul_cancel₀ _ (by positivity : Real.pi/5 ≠ 0)];ring
    rw [hd',abs_neg,abs_mul,abs_of_pos (by positivity : 0 < Real.pi/5)]
    exact hr.trans (by linarith)
  have cosd : (0.95 : ℝ) ≤ Real.cos d := by
    rw [← Real.cos_abs]
    apply le_trans _ (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hd)
    rw [Real.cos_half (by linarith) (by linarith),Real.cos_pi_div_five]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5]
  rw [hw,he,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re,add_comm Real.pi d,Real.cos_add_pi]
  nlinarith [norm_nonneg z]

lemma quad (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^2 - gold*y^2 = 1)
    (h2 : 2 ≤ x^2) : gold^2*(x^2+y^2-1.9*x*y) ≤ 0.665*x^2 := by
  have hlo : 0.555*x ≤ y := by
    have hg := mul_le_mul_of_nonneg_right gb.2.le (sq_nonneg y)
    nlinarith
  have hhi : y ≤ 0.8*x := by
    have hg := mul_le_mul_of_nonneg_right gb.1.le (sq_nonneg y)
    nlinarith
  have hb : x^2+y^2-1.9*x*y ≤ 0.253525*x^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
  apply le_trans (mul_le_mul_of_nonneg_left hb (sq_nonneg gold))
  have : gold^2 * 0.253525 ≤ 0.665 := by linarith [gs,gb.2]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right this (sq_nonneg x)

lemma shrink {u v : ZOmega} (h : Valid u v) (hu : 2 < gaussG u) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 10 ∧ gaussG (synthNextU u v j) ≤ 0.999 * gaussG u := by
  have hg : 3 ≤ gaussG u := by rcases (proposition_4 u).2.2.2.1 with ha|ha|ha <;> linarith
  change 3 ≤ ‖u.toC‖^2 + ‖B u‖^2 at hg
  have hx : 2 ≤ ‖B u‖^2 := by linarith [leunit h]
  obtain ⟨j,hj,hj',hc⟩ := align (B v * conj (B u))
  refine ⟨j,hj,hj',?_⟩
  rw [norm_mul,Complex.norm_conj,← mul_assoc] at hc
  have hb : ‖B (synthNextU u v j)‖^2 ≤ 0.665 * ‖B u‖^2 := by
    simp only [synthNextU,mulB,tb,addB,wpB]
    rw [neg_mul,norm_neg,normR,add_comm (B u),Complex.sq_norm (_ + _),
      Complex.normSq_add,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,norm_mul,
      norm_pow,norm_zpow,wu,one_zpow,one_pow,one_mul]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg gold))
      (quad _ _ (norm_nonneg _) (norm_nonneg _) h.2 hx)
    linarith
  change ‖(synthNextU u v j).toC‖^2 + ‖B (synthNextU u v j)‖^2 ≤
    0.999 * (‖u.toC‖^2 + ‖B u‖^2)
  linarith [leunit (keep h j),sq_nonneg ‖u.toC‖]

end
end FSyn
open FibAnyon.Approx
open scoped ComplexConjugate
namespace FSyn
noncomputable section

lemma mat_append (l m : List Gate) : circuitMat (l++m) = circuitMat l * circuitMat m := by
  simp [circuitMat]
lemma len_append (l m : List Gate) : circuitLength (l++m) = circuitLength l + circuitLength m := by
  simp [circuitLength]
lemma len_le (l : List Gate) : circuitLength l ≤ l.length := List.length_filter_le _ _
lemma mat_T (n : ℕ) : circuitMat (List.replicate n Gate.T) = !![1,0;0,w10^n] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [circuitMat]
  | succ n ih =>
    rw [List.replicate_succ,show Gate.T :: List.replicate n Gate.T =
        [Gate.T] ++ List.replicate n Gate.T from rfl,mat_append,ih,
        show circuitMat [Gate.T] = Gate.T.mat by simp [circuitMat]]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Gate.mat,Matrix.mul_apply,Fin.sum_univ_two,pow_succ']
lemma mat_W (n : ℕ) : circuitMat (List.replicate n Gate.W) = (w10^n) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  induction n with
  | zero => simp [circuitMat]
  | succ n ih =>
    rw [List.replicate_succ,show Gate.W :: List.replicate n Gate.W =
        [Gate.W] ++ List.replicate n Gate.W from rfl,mat_append,ih,
        show circuitMat [Gate.W] = Gate.W.mat by simp [circuitMat]]
    simp [Gate.mat,  smul_smul,pow_succ',mul_comm]

lemma phase (j : ℕ) : w10^j * conj (w10^j) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,wu]; simp

lemma term (u v : ZOmega) (k : ℤ) (h : Valid u v) (hg : gaussG u ≤ 2) :
    circuitMat (terminalCircuit u k) = exactU u v k ∧ circuitLength (terminalCircuit u k) ≤ 9 := by
  obtain ⟨n,hn,hu⟩ := (proposition_4 u).2.2.1 (le_antisymm hg (posG h))
  unfold terminalCircuit
  split
  next a ha =>
    have hua : u = ZOmega.w.pow a := by have h0 := List.find?_some ha; exact of_decide_eq_true h0
    have hw : u.toC = w10^a := by rw [hua,pc,wC]
    have hv : v.toC = 0 := by
      have hx := h.1
      unfold IsExact at hx
      rw [hw,norm_pow,wu,one_pow,one_pow] at hx
      have h0 : 0 < tau := by linarith [τb.1]
      by_contra hn
      have hp := mul_pos h0 (sq_pos_of_pos (norm_pos_iff.mpr hn))
      linarith
    constructor
    · have hbot : w10^a * w10^(k - 2*(a:ℤ) + 5) = -(conj (w10^a)) * w10^k := by
        apply mul_left_cancel₀ (pow_ne_zero a wn)
        rw [← mul_assoc,← pow_add, ← zpow_natCast, ← zpow_add₀ wn,
          show ((a+a:ℕ):ℤ)+(k-2*a+5)=k+5 by omega,zpow_add₀ wn,zpow_ofNat,wf]
        linear_combination w10^k * phase a
      rw [mat_append,mat_W,mat_T,wmod,Matrix.smul_mul,one_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [exactU,hw,hv,Complex.star_def,hbot]
    · rw [len_append,show circuitLength (List.replicate a Gate.W) = 0 by
          simp [circuitLength],zero_add]
      refine (len_le _).trans ?_
      rw [List.length_replicate]; omega
  next ha =>
    have := List.find?_eq_none.mp ha n (List.mem_range.mpr hn)
    simp [hu] at this

lemma mat_id (s t a b x y z : ℂ) (hs : s^2=t) (ht : t^2+t=1)
    (hab : a*b=1) (hac : a*conj a=1) (htc : conj t=t) :
    (!![1,0;0,b] * !![t,s;s,-t]) *
      !![t*(x+a*y), conj (x-t*(a*y))*s*(z*a*(-1));
        (x-t*(a*y))*s,-(conj (t*(x+a*y)))*(z*a*(-1))] =
      !![x,conj y*s*z;y*s,-(conj x)*z] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,htc]
  · linear_combination x*ht + (x-t*a*y)*hs
  · linear_combination s*z*conj y * (a*conj a) * ht + s*z*conj y*hac
  · linear_combination s*y*a*b*ht + s*y*hab
  · linear_combination -(conj x)*z*a*b*ht - (conj x)*z*hab -
      (conj x-t*conj a*conj y)*z*a*b*hs

lemma mat_step (u v : ZOmega) (j : ℕ) (k : ℤ) (hj : j ≤ 10) :
    circuitMat (List.replicate (10-j) Gate.T ++ [Gate.F]) *
      exactU (synthNextU u v j) (nextV u v j) (k + j + 5) = exactU u v k := by
  have he : w10^j * w10^(10-j) = 1 := by
    rw [← pow_add,Nat.add_sub_of_le hj,show 10=5*2 by decide,pow_mul,wf];norm_num
  have hs : ((Real.sqrt tau:ℝ):ℂ)^2 = tau := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ tau by linarith [τb.1])
  have ht : (tau:ℂ)^2+tau = 1 := by exact_mod_cast tausq
  rw [mat_append,mat_T,show circuitMat [Gate.F] = Gate.F.mat by simp [circuitMat]]
  simp only [Gate.mat,exactU,synthNextU,nextV,addC,mulC,subC,wpC,tc,zpow_add₀ wn,
    zpow_natCast,zpow_ofNat,wf,Complex.star_def]
  exact mat_id _ _ _ _ _ _ _ hs ht he (phase j) (Complex.conj_ofReal _)
end
end FSyn
open FibAnyon.Approx
open scoped ComplexConjugate
namespace FSyn
noncomputable section
lemma fold_best (f : ℕ → ℝ) (l : List ℕ) (n : ℕ) :
    let b := l.foldl (fun a j => if f j < f a then j else a) n
    (b = n ∨ b ∈ l) ∧ f b ≤ f n ∧ ∀ j ∈ l, f b ≤ f j := by
  induction l generalizing n with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have hh := ih (if f i < f n then i else n)
    grind

lemma chosen {u v : ZOmega} (h : Valid u v) (hu : 2 < gaussG u) :
    synthBestJ u v ≤ 10 ∧
    gaussG (synthNextU u v (synthBestJ u v)) ≤ 0.999 * gaussG u := by
  have hh := fold_best (fun j => gaussG (synthNextU u v j)) ((List.range 10).map (·+1)) 1
  change (synthBestJ u v = 1 ∨ synthBestJ u v ∈ _) ∧ _ ∧ _ at hh
  obtain ⟨j,hj,hj',hs⟩ := shrink h hu
  constructor
  · rcases hh.1 with e|e
    · omega
    obtain ⟨k,hk,he⟩ := List.mem_map.mp e
    rw [List.mem_range] at hk
    omega
  · exact le_trans (hh.2.2 j (List.mem_map.mpr ⟨j-1,List.mem_range.mpr (by omega),by omega⟩)) hs

def rate : ℝ := 11 / -Real.log 0.999
lemma rate_pos : 0 < rate := div_pos (by norm_num) (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num)))
lemma rate_eq : rate * Real.log 0.999 = -11 := by
  unfold rate
  have hn : Real.log 0.999 ≠ 0 := ne_of_lt (Real.log_neg (by norm_num) (by norm_num))
  field_simp

lemma loop (n : ℕ) (u v : ZOmega) (k : ℤ) (l : List Gate)
    (h : Valid u v) (hn : gaussG u ≤ n) :
    circuitMat (synthLoop n u v k l) = circuitMat l * exactU u v k ∧
    (circuitLength (synthLoop n u v k l) : ℝ) ≤ circuitLength l + 9 + rate * Real.log (gaussG u) := by
  induction n generalizing u v k l with
  | zero => norm_num at hn; linarith [posG h]
  | succ n ih =>
    rw [synthLoop]
    split
    next hu =>
      let j := synthBestJ u v
      let x := synthNextU u v j
      let y := nextV u v j
      have hv : Valid x y := keep h j
      obtain ⟨hj,hx⟩ := chosen h hu
      change gaussG x ≤ 0.999 * gaussG u at hx
      have hp : 0 < gaussG u := by linarith
      have hxp : 0 < gaussG x := by linarith [posG hv]
      have hlt : gaussG x < gaussG u := by linarith
      have hx' : gaussG x ≤ (n:ℝ) := by
        obtain ⟨m,hme⟩ := (proposition_4 x).1
        obtain ⟨a,hae⟩ := (proposition_4 u).1
        rw [hme,hae] at hlt
        rw [hae] at hn
        rw [hme]
        have hma : m < a := by exact_mod_cast hlt
        have han : a ≤ (n:ℤ)+1 := by exact_mod_cast hn
        exact_mod_cast (show m ≤ (n:ℤ) by omega)
      have hlog := Real.log_le_log hxp hx
      rw [Real.log_mul (by norm_num) hp.ne'] at hlog
      have hr := mul_le_mul_of_nonneg_left hlog rate_pos.le
      rw [mul_add,rate_eq] at hr
      let l' := l ++ List.replicate (10-j) Gate.T ++ [Gate.F]
      have hl : (circuitLength l' : ℝ) ≤ (circuitLength l : ℝ)+11 := by
        unfold l'
        rw [len_append,len_append]
        push_cast
        have e : circuitLength (List.replicate (10-j) Gate.T) ≤ 10 :=
          le_trans (len_le _) (by simp)
        have e' : circuitLength [Gate.F] ≤ 1 := len_le _
        exact_mod_cast (show circuitLength l + circuitLength (List.replicate (10-j) Gate.T) + circuitLength [Gate.F] ≤ circuitLength l + 11 by omega)
      have hi := ih x y (k+j+5) l' hv hx'
      refine ⟨hi.1.trans ?_,le_trans hi.2 (by linarith)⟩
      unfold l'
      rw [List.append_assoc,mat_append,Matrix.mul_assoc]; exact congrArg (circuitMat l * ·) (mat_step u v j k hj)
    next hu =>
      have ht := term u v k h (le_of_not_gt hu)
      rw [mat_append,ht.1,len_append]
      push_cast
      have hl := Real.log_nonneg (show 1 ≤ gaussG u by linarith [posG h])
      exact ⟨rfl,by linarith [show (circuitLength (terminalCircuit u k):ℝ) ≤ 9 by exact_mod_cast ht.2,mul_nonneg rate_pos.le hl]⟩

lemma synth {u v : ZOmega} (h : Valid u v) (k : ℤ) :
    circuitMat (exactSynthesize u v k) = exactU u v k ∧
    (circuitLength (exactSynthesize u v k) : ℝ) ≤ 9 + rate * Real.log (gaussG u) := by
  have he := loop _ u v k [] h (Nat.le_ceil (gaussG u))
  have hm : circuitMat [] = 1 := rfl
  have hl : circuitLength [] = 0 := rfl
  rw [hm,hl,one_mul,Nat.cast_zero,zero_add] at he
  exact he
end
end FSyn
open FibAnyon.Approx
open scoped ComplexConjugate
namespace FSyn
noncomputable section
lemma tpos : 0 < tau := by linarith [τb.1]
lemma gpos : 0 < gold := by linarith [gb.1]
lemma scale_prod (m : ℕ) : gold^m*tau^m = 1 := by rw [← mul_pow,gτ,one_pow]
lemma size {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    2 ≤ sampleM ε 1 ∧ tau^(sampleM ε 1-1) ≤ gold^(sampleM ε 1)*ε^2/4 ∧
      gold^(sampleM ε 1) ≤ 5 * (1/ε) := by
  have ht : tau < 1 := by linarith [τb.2]
  let d := Real.sqrt (gold/4)
  have hd : d^2 = gold/4 := Real.sq_sqrt (by linarith [gb.1])
  have hn : 0 ≤ d := Real.sqrt_nonneg _
  have hd1 : 0.6 ≤ d := by nlinarith [gb.1]
  have hd2 : d < 1 := by nlinarith [gb.2]
  have hp : 0 < d*ε := mul_pos (by linarith) he
  have hlt : d*ε < 1 := by nlinarith
  let y := Real.logb tau (d*ε)
  have hy : 0 < y := Real.logb_pos_of_base_lt_one tpos ht hp hlt
  let n := ⌈y⌉.toNat
  have hn0 : 0 < ⌈y⌉ := Int.ceil_pos.mpr hy
  have hnn : 1 ≤ n := by unfold n; omega
  have heq : sampleM ε 1 = n+1 := by
    simp only [sampleM,mul_one]
    change (⌈y⌉ + 1).toNat = _
    unfold n
    omega
  have hne : (n:ℝ) = (⌈y⌉:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0.le
  have h1 : tau^n ≤ d*ε := by
    rw [← Real.rpow_natCast,← Real.logb_le_iff_le_rpow_of_base_lt_one tpos ht hp,hne]
    exact Int.le_ceil y
  have h2 : d*ε ≤ tau^(n-1) := by
    rw [← Real.rpow_natCast,← Real.le_logb_iff_rpow_le_of_base_lt_one tpos ht hp,
      Nat.cast_sub hnn,hne,Nat.cast_one]
    exact (sub_le_iff_le_add.mpr (Int.ceil_lt_add_one y).le)
  have hnprod : gold^(n+1)*tau^n = gold := by
    rw [pow_succ',mul_assoc,scale_prod,mul_one]
  have hnpos : 0 < tau^n := pow_pos tpos _
  rw [heq,Nat.add_sub_cancel]
  refine ⟨by omega,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hnpos
    calc
      _ = (tau^n)^2 := by ring
      _ ≤ (d*ε)^2 := pow_le_pow_left₀ hnpos.le h1 2
      _ = _ := by rw [mul_pow,hd];linear_combination -(ε^2/4)*hnprod
  · have h3 : 0.36*ε ≤ tau^n := by
      calc
        _ ≤ d*ε*tau := by
          have := mul_le_mul hd1 (show 0.6 ≤ tau by linarith [τb.1]) (by norm_num) hn
          nlinarith [mul_le_mul_of_nonneg_right this he.le]
        _ ≤ tau^(n-1)*tau := mul_le_mul_of_nonneg_right h2 tpos.le
        _ = _ := by rw [← pow_succ,Nat.sub_add_cancel hnn]
    rw [← mul_div_assoc,mul_one,le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_left h3 (pow_pos gpos (n+1)).le
    nlinarith [gb.2]

def δ : ZOmega := ⟨-1,2,-1,1⟩
def pair (a : ℤ × ℤ) : ZOmega := ⟨a.1,0,a.2,-a.2⟩
def coord (a : ℤ × ℤ) : ℝ := a.1 + a.2*tau
lemma delta_id : δ.toC = (Real.sqrt (2-tau) : ℂ)*Complex.I := by
  have hd : δ.toC = 2*w10 - (gold:ℂ) := by
    rw [← gc]
    simp [δ,ZOmega.goldZ,ZOmega.toC]
    ring
  have ht : 2 * Real.sin (Real.pi / 5) = Real.sqrt (2-tau) := by
    have hp : 0 < Real.sin (Real.pi/5) := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hh := Real.sin_sq_add_cos_sq (Real.pi/5)
    rw [Real.cos_pi_div_five] at hh
    symm
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by linarith : 0 < 2*Real.sin (Real.pi/5))).mpr
    unfold tau
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  rw [hd,we,← ht]
  apply Complex.ext <;> simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.cos_pi_div_five,Complex.re_ofNat,Complex.im_ofNat,gold] <;> ring

lemma pairC (a : ℤ × ℤ) : (pair a).toC = (coord a : ℂ) := by
  have h := tc
  simp [ZOmega.tauZ,ZOmega.toC] at h
  unfold coord
  push_cast
  rw [← h]
  simp [pair,ZOmega.toC]
  ring
lemma pairB (a : ℤ × ℤ) : B (pair a) = ((a.1:ℝ)-a.2*gold : ℝ) := by
  have h := tb
  simp [B,ZOmega.tauZ,ZOmega.bullet,ZOmega.toC] at h
  simp [B,pair,ZOmega.bullet,ZOmega.toC]
  linear_combination (a.2:ℂ) * h
lemma deltaB : ‖B δ‖ ≤ 5 := by
  have hh := (proposition_4 δ).2.2.2.2
  change ‖δ.toC‖^2 + ‖B δ‖^2 ≤ _ at hh
  norm_num [δ] at hh ⊢
  nlinarith [sq_nonneg ‖δ.toC‖]
end
end FSyn
open FibAnyon.Approx
namespace FSyn
noncomputable section
def xc (S θ ε y : ℝ) :=
  (S * ((1-ε^2/2)*Real.cos θ + ε * Real.sqrt (1-ε^2/4)*Real.sin θ) -
      ε^2*S/(4*Real.cos θ)) -
    (y - S * (Real.sin θ - ε * (Real.sqrt (4-ε^2) * Real.cos θ + ε * Real.sin θ)/2))*Real.tan θ

lemma projected (S θ ε y : ℝ) (ht : 0 ≤ θ) (ht' : θ ≤ Real.pi/5) :
    xc S θ ε y * Real.cos θ + y * Real.sin θ = S * (1 - 3*ε^2/4) := by
  have hc := Real.cos_pos_of_mem_Ioo (x := θ) (by constructor <;> linarith [Real.pi_pos])
  have hs : Real.sqrt (4-ε^2) = 2 * Real.sqrt (1-ε^2/4) := by
    rw [show 4-ε^2=4*(1-ε^2/4) by ring,Real.sqrt_mul (by norm_num)]
    norm_num
  unfold xc
  rw [Real.tan_eq_sin_div_cos,hs,sub_mul, mul_assoc (_ - _) (_ / _) (Real.cos θ),
    div_mul_cancel₀ _ hc.ne']
  have eq : (ε^2*S/(4*Real.cos θ))*Real.cos θ = ε^2*S/4 := by field_simp
  rw [sub_mul,eq]
  linear_combination S*(1-ε^2/2)* Real.sin_sq_add_cos_sq θ

lemma shape (θ ε : ℝ) (j : ℕ) :
    ∃ y : ℝ, let m := sampleM ε 1
             let b := approxReal y m
             let a := approxReal (xc (gold^m) θ ε (coord b * Real.sqrt (2-tau))) m
             randomSample θ ε 1 j = pair a + δ * pair b := by
  let m := sampleM ε 1
  let S := gold^m
  let ymin := S * (Real.sin θ - ε * (Real.sqrt (4-ε^2) * Real.cos θ + ε * Real.sin θ)/2)
  let ymax := S * (Real.sin θ + ε * (Real.sqrt (4-ε^2) * Real.cos θ - ε * Real.sin θ)/2)
  refine ⟨(ymin + j*(ymax-ymin)/(sampleN ε 1 : ℝ))/Real.sqrt (2-tau),?_⟩
  simp only [randomSample,one_mul, Id.run,xc,coord,pair,δ]
  rfl

lemma res (a b : ℤ × ℤ) :
    (pair a + δ * pair b).toC.re = coord a ∧
    (pair a + δ * pair b).toC.im = coord b * Real.sqrt (2-tau) := by
  rw [addC,mulC,delta_id,pairC,pairC]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im]
  constructor <;> ring

lemma precision (θ ε : ℝ) (j : ℕ) (ht : 0 ≤ θ) (ht' : θ ≤ Real.pi/5)
    (he : 0 < ε) (he' : ε ≤ 1/2) :
    gold^(sampleM ε 1) * (1-ε^2) ≤
      ((randomSample θ ε 1 j).toC * Complex.exp (-(θ*Complex.I))).re := by
  obtain ⟨y,h⟩ := shape θ ε j
  let m := sampleM ε 1
  let b := approxReal y m
  let z := coord b * Real.sqrt (2-tau)
  let x := xc (gold^m) θ ε z
  let a := approxReal x m
  change randomSample θ ε 1 j = pair a + δ * pair b at h
  have hpos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [Real.pi_pos])
  have hx : x - coord a ≤ gold^m*ε^2/4 := by
    apply le_trans (le_abs_self _)
    apply le_trans (lemma_18 x m (size he he').1).1
    refine le_trans ?_ (size he he').2.1
    exact mul_le_of_le_one_right (pow_pos tpos _).le (sub_le_self _ (pow_pos tpos _).le)
  have hs : 0 ≤ gold^m*ε^2/4 := by have := gpos; positivity
  have hu := (mul_le_mul_of_nonneg_right hx hpos.le).trans
    (mul_le_of_le_one_right hs (Real.cos_le_one _))
  rw [h,Complex.mul_re,(res a b).1,(res a b).2]
  have eq : -((θ:ℂ)*Complex.I) = ((-θ:ℝ):ℂ)*Complex.I := by push_cast;ring
  rw [eq,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.cos_neg,Real.sin_neg]
  have hz := projected (gold^m) θ ε z ht ht'
  change gold^m*(1-ε^2) ≤ coord a * _ - z * _
  change x * _ + _ = _ at hz
  linarith

end
end FSyn
open FibAnyon.Approx
open scoped ComplexConjugate
namespace FSyn
noncomputable section

def U (k : ℤ) (m : ℕ) (z : ZOmega) := ZOmega.wpow k * ZOmega.tauZ.pow m * z
def V (m : ℕ) (x : ZOmega) := ZOmega.tauZ.pow m * x
lemma normU (k : ℤ) (m : ℕ) (z : ZOmega) :
    ‖(U k m z).toC‖ = tau^m * ‖z.toC‖ := by
  simp only [U,mulC,pc,tc,wpC,norm_mul,norm_zpow,wu,one_zpow,one_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos tpos]
lemma normB (k : ℤ) (m : ℕ) (z : ZOmega) :
    ‖B (U k m z)‖ = gold^m * ‖B z‖ := by
  simp only [U,mulB,pb,tb,wpB,norm_mul,norm_zpow,wu,one_zpow,one_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos gpos,norm_neg,one_pow]
lemma valid (k : ℤ) (m : ℕ) (z x : ZOmega)
    (hx : x*x.conj = ZOmega.goldZ * (ZOmega.goldZ.pow (2*m) - z*z.conj)) :
    Valid (U k m z) (V m x) := by
  have h1 := congrArg ZOmega.toC hx
  have h2 := congrArg B hx
  simp only [mulC,cjC,subC,pc,gc,Complex.mul_conj,Complex.normSq_eq_norm_sq] at h1
  simp only [mulB,cjB,subB,pb,bg,Complex.mul_conj,Complex.normSq_eq_norm_sq] at h2
  norm_cast at h1 h2
  have hs : tau^m * gold^m = 1 := by rw [mul_comm,scale_prod]
  constructor
  · unfold IsExact
    rw [normU]
    simp only [V,mulC,pc,tc,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tpos]
    rw [mul_pow,mul_pow,h1,mul_comm 2 m,pow_mul]
    calc
      _ = (tau^m)^2 * (‖z.toC‖^2 + gold*tau*((gold^m)^2 - ‖z.toC‖^2)) := by ring
      _ = 1 := by rw [gτ,one_mul,add_sub_cancel,← mul_pow,hs,one_pow]
  · rw [normB]
    simp only [V,mulB,pb,tb,norm_mul,norm_pow,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos gpos]
    rw [mul_pow,mul_pow,h2,pow_mul,neg_sq,← pow_mul tau 2 m,mul_comm 2 m,pow_mul]
    calc
      _ = (gold^m)^2 * (‖B z‖^2 + gold*tau*((tau^m)^2 - ‖B z‖^2)) := by ring
      _ = 1 := by rw [gτ,one_mul,add_sub_cancel,← mul_pow,scale_prod,one_pow]

lemma Usmall {k : ℤ} {m : ℕ} {z v : ZOmega} (h : Valid (U k m z) v) :
    ‖z.toC‖ ≤ gold^m := by
  have he := leunit h
  have hn : ‖(U k m z).toC‖ ≤ 1 := by nlinarith
  rw [normU] at hn
  have hh := mul_le_mul_of_nonneg_left hn (pow_pos gpos m).le
  rwa [← mul_assoc,scale_prod,one_mul,mul_one] at hh
end
end FSyn
open FibAnyon.Approx
open scoped ComplexConjugate
namespace FSyn
noncomputable section

lemma bpair {m : ℕ} (hm : 2 ≤ m) (x : ℝ)
    (hh : |coord (approxReal x m)| ≤ gold^m) : ‖B (pair (approxReal x m))‖ ≤ 4 * gold^m := by
  rw [pairB, Complex.norm_real, Real.norm_eq_abs]
  have hb := (lemma_18 x m hm).2
  unfold coord at hh
  have hg : |tau+gold| ≤ 3 := by
    rw [abs_of_pos (add_pos tpos gpos)]
    linarith [τb.2,gb.2]
  let a := approxReal x m
  change |(a.1:ℝ) - a.2*gold| ≤ _
  rw [show (a.1:ℝ)-a.2*gold = ((a.1:ℝ)+a.2*tau) - a.2*(tau+gold) by ring]
  refine le_trans (abs_sub _ _) ?_
  rw [abs_mul]
  have hi := mul_le_mul hb hg (abs_nonneg _) (pow_pos gpos m).le
  unfold a
  linarith

lemma smallB {θ ε : ℝ} {j : ℕ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (hs : ‖(randomSample θ ε 1 j).toC‖ ≤ gold^(sampleM ε 1)) :
    ‖B (randomSample θ ε 1 j)‖ ≤ 24 * gold^(sampleM ε 1) := by
  obtain ⟨y,h⟩ := shape θ ε j
  let m := sampleM ε 1
  let x := xc (gold^m) θ ε (coord (approxReal y m)*Real.sqrt (2-tau))
  let a := approxReal x m
  let b := approxReal y m
  change randomSample θ ε 1 j = pair a + δ * pair b at h
  rw [h] at hs ⊢
  have ha : |coord a| ≤ gold^m := by
    rw [← (res a b).1]
    exact le_trans (Complex.abs_re_le_norm _) hs
  have hb : |coord b| ≤ gold^m := by
    have h1 : 1 ≤ Real.sqrt (2-tau) := Real.le_sqrt_of_sq_le (by linarith [τb.2])
    calc
      _ ≤ |coord b * Real.sqrt (2-tau)| := by
        rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
        exact le_mul_of_one_le_right (abs_nonneg _) h1
      _ ≤ _ := by rw [← (res a b).2];exact le_trans (Complex.abs_im_le_norm _) hs
  rw [addB,mulB]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul]
  have hi := mul_le_mul deltaB (bpair (size he he').1 y hb) (norm_nonneg _) (by norm_num)
  unfold a b m
  linarith [bpair (size he he').1 x ha]

lemma logG {θ ε : ℝ} {j : ℕ} {k : ℤ} {v : ZOmega} (he : 0 < ε) (he' : ε ≤ 1/2)
    (h : Valid (U k (sampleM ε 1) (randomSample θ ε 1 j)) v) :
    Real.log (gaussG (U k (sampleM ε 1) (randomSample θ ε 1 j))) ≤
      Real.log 577 + 4*(Real.log 5 + Real.log (1/ε)) := by
  let m := sampleM ε 1
  let u := U k m (randomSample θ ε 1 j)
  have hg : 2 ≤ gaussG u := posG h
  have h1 : 1 ≤ gold^m := one_le_pow₀ (by linarith [gb.1])
  have hb : ‖B u‖ ≤ 24*(gold^m)^2 := by
    unfold u
    rw [normB]
    exact le_trans (mul_le_mul_of_nonneg_left (smallB he he' (Usmall h)) (pow_pos gpos m).le)
      (le_of_eq (by unfold m; ring))
  have hx : gaussG u ≤ 577 * (gold^m)^4 := by
    have hn : 1 ≤ (gold^m)^4 := one_le_pow₀ h1
    change ‖u.toC‖^2 + ‖B u‖^2 ≤ _
    have hz : ‖u.toC‖^2 ≤ 1 := leunit h
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hb 2]
  have hl := Real.log_le_log (show 0 < gaussG u by linarith) hx
  have h' := Real.log_le_log (pow_pos gpos m) (size he he').2.2
  rw [Real.log_mul (by norm_num) (by positivity)] at h'
  rw [Real.log_mul (by norm_num) (pow_pos (pow_pos gpos m) _).ne',Real.log_pow] at hl
  push_cast at hl
  exact hl.trans (by linarith)

lemma close {φ ε : ℝ} {k : ℤ} {j : ℕ} {v : ZOmega} (he : 0 < ε) (he' : ε ≤ 1/2)
    (ht : 0 ≤ rzTheta φ k) (ht' : rzTheta φ k ≤ Real.pi/5)
    (h : Valid (U k (sampleM ε 1) (rzSample φ ε k j)) v) :
    FibAnyon.Approx.dist (exactU (U k (sampleM ε 1) (rzSample φ ε k j)) v 5) (Rz φ) ≤ ε := by
  let m := sampleM ε 1
  let z := rzSample φ ε k j
  let u := U k m z
  have hsym (x y : Matrix (Fin 2) (Fin 2) ℂ) :
      FibAnyon.Approx.dist x y = FibAnyon.Approx.dist y x := by
    unfold FibAnyon.Approx.dist
    rw [← norm_star (Matrix.trace (x*y.conjTranspose)),← Matrix.trace_conjTranspose,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  rw [hsym,distance_display _ _ _ h.1]
  apply Real.sqrt_le_iff.mpr
  refine ⟨he.le,?_⟩
  have heq : u.toC * Complex.exp (φ * Complex.I / 2) =
      (tau^m:ℂ)*(z.toC * Complex.exp (-(rzTheta φ k * Complex.I))) := by
    have hphase : Complex.exp (-(rzTheta φ k * Complex.I)) =
        w10^k * Complex.exp (φ*Complex.I/2) := by
      rw [w10,← Complex.exp_int_mul,← Complex.exp_add]
      unfold rzTheta;push_cast;congr 1;ring
    simp only [u,U,mulC,wpC,pc,tc,hphase]
    ring
  change 1 - |(u.toC * Complex.exp (φ * Complex.I / 2)).re| ≤ _
  have hp := mul_le_mul_of_nonneg_left (precision _ _ j ht ht' he he') (pow_pos tpos m).le
  rw [← mul_assoc,mul_comm (tau^m),scale_prod,one_mul] at hp
  rw [heq,← Complex.ofReal_pow, Complex.re_ofReal_mul]
  change 1-ε^2 ≤ tau^m * (z.toC * _).re at hp
  linarith [hp.trans (le_abs_self _)]
end
end FSyn
open FSyn
theorem solution :
    ∃ K : ℝ, 0 < K ∧ ∀ (φ ε : ℝ), 0 < ε → ε ≤ 1/2 →
      ∀ k : ℤ, 0 ≤ rzTheta φ k → rzTheta φ k ≤ Real.pi/5 →
      ∀ j : ℕ, 1 ≤ j → j ≤ sampleN ε 1 - 1 →
      ∀ x : ZOmega, x * x.conj = rzXi φ ε k j →
        dist (circuitMat (rzOutput φ ε k j x)) (Rz φ) ≤ ε ∧
        (circuitLength (rzOutput φ ε k j x) : ℝ) ≤
          K * Real.log (1/ε) := by
  let A := 9 + rate * (Real.log 577 + 4 * Real.log 5)
  have ha : 0 < A := by
    have h1 := Real.log_pos (show (1:ℝ) < 577 by norm_num)
    have h2 := Real.log_pos (show (1:ℝ) < 5 by norm_num)
    have := rate_pos
    unfold A; positivity
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨A / Real.log 2 + 4*rate, add_pos (div_pos ha h2) (mul_pos (by norm_num) rate_pos), ?_⟩
  intro φ ε he he' k ht ht' j _ _ x hx
  let m := sampleM ε 1
  let z := rzSample φ ε k j
  have h := valid k m z x hx
  change FibAnyon.Approx.dist (circuitMat (exactSynthesize (U k m z) (V m x) 5)) (Rz φ) ≤ ε ∧
    (circuitLength (exactSynthesize (U k m z) (V m x) 5) : ℝ) ≤ _
  rw [(synth h 5).1]
  refine ⟨close he he' ht ht' h, le_trans (synth h 5).2 ?_⟩
  have hg : Real.log (gaussG (U k m z)) ≤ Real.log 577 + 4*(Real.log 5 + Real.log (1/ε)) :=
    logG (θ := rzTheta φ k) (j := j) (k := k) he he' h
  have hl : Real.log 2 ≤ Real.log (1/ε) := Real.log_le_log (by norm_num)
    ((le_div_iff₀ he).mpr (by linarith))
  have hi : A ≤ A / Real.log 2 * Real.log (1/ε) := by
    simpa only [div_mul_cancel₀ _ h2.ne'] using mul_le_mul_of_nonneg_left hl (div_pos ha h2).le
  unfold A at *
  linarith [mul_le_mul_of_nonneg_left hg rate_pos.le]
