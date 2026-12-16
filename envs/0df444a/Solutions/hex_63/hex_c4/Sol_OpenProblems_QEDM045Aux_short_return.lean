-- Prove2me | solution 1 for OpenProblems.QEDM045Aux.short_return
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T21:34:20.210601+00:00
-- url     : https://prove2.me/submissions/a5fe2352-b2f3-43fd-ac8d-19dd1daf318f

import Theorems.hex_0b.hex_aa.Thm_OpenProblems_QEDM045Aux_short_arc_0_8
import Theorems.hex_e8.hex_f7.Thm_OpenProblems_QEDM045Aux_short_arc_8_16
import Theorems.hex_02.hex_73.Thm_OpenProblems_QEDM045Aux_short_arc_16_24
import Theorems.hex_a1.hex_eb.Thm_OpenProblems_QEDM045Aux_short_arc_24_32
import Theorems.hex_0e.hex_42.Thm_OpenProblems_QEDM045Aux_short_arc_32_40
import Theorems.hex_19.hex_6e.Thm_OpenProblems_QEDM045Aux_short_arc_40_48
import Theorems.hex_0b.hex_5e.Thm_OpenProblems_QEDM045Aux_short_arc_48_56
import Theorems.hex_15.hex_0c.Thm_OpenProblems_QEDM045Aux_short_arc_56_64
import Theorems.hex_d1.hex_ff.Thm_OpenProblems_QEDM045Aux_short_arc_64_72
import Theorems.hex_d1.hex_19.Thm_OpenProblems_QEDM045Aux_short_arc_72_80
import Theorems.hex_1e.hex_91.Thm_OpenProblems_QEDM045Aux_short_arc_80_88
import Theorems.hex_34.hex_2f.Thm_OpenProblems_QEDM045Aux_short_arc_88_96
import Theorems.hex_60.hex_75.Thm_OpenProblems_QEDM045Aux_short_arc_96_104
import Theorems.hex_bb.hex_c8.Thm_OpenProblems_QEDM045Aux_short_arc_104_112
import Theorems.hex_ed.hex_8d.Thm_OpenProblems_QEDM045Aux_short_arc_112_120
import Theorems.hex_36.hex_ee.Thm_OpenProblems_QEDM045Aux_short_arc_120_128
import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045
set_option autoImplicit false
namespace Step
noncomputable section
abbrev P := List ℤ
def ev : P → ℝ → ℝ
 | [], _ => 0
 | a::l,t => a+t*ev l t
def wt : P → ℕ
 | [] => 0
 | a::l => a.natAbs+wt l
def plus : P → P → P
 | [],r => r
 | a::l,[] => a::l
 | a::l,b::r => (a+b)::plus l r
def scale (a : ℤ) (p : P) := p.map (a * ·)
def times : P → P → P
 | [],_ => []
 | a::l,r => plus (scale a r) (0::times l r)
def dxFrom (n : ℤ) : P → P
 | [] => []
 | a::l => (n*a)::dxFrom (n+1) l
def dx (p : P) := dxFrom 1 p.tail
lemma dxev (p : P) (t : ℝ) (n : ℤ) :
    ev (dxFrom n p) t = n * ev p t + t*ev (dx p) t := by
  induction p generalizing n with
  | nil => simp [dx,dxFrom,ev]
  | cons a l ih =>
    rw [dxFrom,ev,ih,ev,show dx (a::l) = dxFrom 1 l by rfl,ih]
    push_cast
    ring
theorem ep (p q : P) (t : ℝ) : ev (plus p q) t = ev p t + ev q t := by
  induction p generalizing q with
  | nil => simp [ev,plus]
  | cons a l ih => cases q <;> simp [ev,plus,ih] <;> ring
theorem es (a : ℤ) (p : P) (t : ℝ) : ev (scale a p) t = a * ev p t := by
  unfold scale
  induction p <;> simp_all [ev] <;> ring
theorem et (p q : P) (t : ℝ) : ev (times p q) t = ev p t * ev q t := by
  induction p <;> simp_all [ev,times,ep,es] <;> ring
theorem ed (p : P) (t : ℝ) : HasDerivAt (ev p) (ev (dx p) t) t := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons a l ih =>
    rw [show dx (a::l) = dxFrom 1 l by rfl,dxev,Int.cast_one,one_mul]
    change HasDerivAt (fun x => (a:ℝ)+x*ev l x) _ _
    simpa [mul_comm] using (((hasDerivAt_id' t).mul ih).const_add (a:ℝ))
theorem ew (p : P) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : |ev p t| ≤ (wt p:ℝ) := by
  induction p with
  | nil => simp [ev,wt]
  | cons a l ih =>
    rw [ev,wt,Nat.cast_add,show (a.natAbs:ℝ) = |(a:ℝ)| by rw [← Int.cast_abs, ← Int.cast_natCast,Int.natCast_natAbs]]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans ih
def D : ℤ := 10^100
def val (p : P) (t : ℝ) := ev p t / D
theorem vd (p : P) (t : ℝ) : HasDerivAt (val p) (val (dx p) t) t :=
  (ed p t).div_const _
def e : ℝ := 1/10^14
theorem epos : 0 < e := by norm_num [e]
def good (p q r : P) : Prop :=
  wt (plus (scale D (dx p)) (scale (-1) (times q r))) ≤ 10^186
instance (p q r : P) : Decidable (good p q r) := by unfold good; infer_instance
theorem closeD (p q r : P) (ok : good p q r) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |val (dx p) t - val q t * val r t| ≤ e := by
  have b := (ew _ ht).trans (Nat.cast_le (α := ℝ) |>.mpr ok)
  rw [ep,es,es,et] at b
  unfold val e
  have eq : (ev (dx p) t / D - ev q t / D * (ev r t / D)) =
      ((D:ℝ) * ev (dx p) t + ((-1:ℤ):ℝ) * (ev q t * ev r t)) / (D:ℝ)^2 := by
    push_cast
    field_simp [show (D:ℝ) ≠ 0 by norm_num [D]]
    <;> ring
  rw [eq,abs_div]
  exact (div_le_div_of_nonneg_right b (abs_nonneg _)).trans (by norm_num [D])
def total : P → ℤ
 | [] => 0
 | a::l => a + total l
theorem endVal (p : P) : val p 1 = (total p : ℝ)/D := by
  unfold val
  congr 1
  induction p <;> simp_all [ev,total]
theorem startVal (p : P) : val p 0 = ((p.headD 0:ℤ):ℝ)/D := by
  cases p <;> simp [val,ev]
end
end Step

namespace Step
open Real
noncomputable section
abbrev I := Set.Icc (0:ℝ) 1
theorem mvt {f g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (df : ∀ x, HasDerivAt f (g x) x) (h : ∀ x ∈ I, |g x| ≤ b)
    (t : ℝ) (ht : t ∈ I) : |f t - f 0| ≤ b := by
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (fun x _ => (df x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs];exact h x hx)
    (convex_Icc (0:ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] at H
  exact H.trans (mul_le_of_le_one_right hb ht.2)

def okTrig (x s c : P) := good s c (dx x) ∧ good c (scale (-1) s) (dx x)
instance (x s c : P) : Decidable (okTrig x s c) := by unfold okTrig;infer_instance
def aa (x s c : ℝ) := s*cos x-c*sin x
def bb (x s c : ℝ) := s*sin x+c*cos x-1
def frame (x s c b : ℝ) := |aa x s c| ≤ b ∧ |bb x s c| ≤ b
theorem twoterms {a b c d : ℝ} (ha : |a| ≤ e) (hb : |b| ≤ e)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) : |a*c + b*d| ≤ 2*e := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,two_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hc).trans ha)
    ((mul_le_of_le_one_right (abs_nonneg _) hd).trans hb)

theorem rotate (x s c : P) (ok : okTrig x s c) {b : ℝ}
    (start : frame (val x 0) (val s 0) (val c 0) b)
    (t : ℝ) (ht : t ∈ I) : frame (val x t) (val s t) (val c t) (2*e+b) := by
  let f := fun u => aa (val x u) (val s u) (val c u)
  let g := fun u => bb (val x u) (val s u) (val c u)
  let ds := fun u => val (dx s) u - val c u * val (dx x) u
  let dc := fun u => val (dx c) u + val s u * val (dx x) u
  have bounds (u : ℝ) (hu : u ∈ I) : |ds u| ≤ e ∧ |dc u| ≤ e := by
    refine ⟨closeD _ _ _ ok.1 hu,?_⟩
    have H := closeD _ _ _ ok.2 hu
    rw [show val (scale (-1) s) u = -val s u by simp [val,es,neg_div],neg_mul,sub_neg_eq_add] at H
    exact H
  have df (u : ℝ) : HasDerivAt f (ds u*cos (val x u)+dc u*(-sin (val x u))) u := by
    convert (((vd s u).mul (vd x u).cos).sub ((vd c u).mul (vd x u).sin)) using 1 <;> try rfl
    unfold ds dc
    ring
  have dg (u : ℝ) : HasDerivAt g (ds u*sin (val x u)+dc u*cos (val x u)) u := by
    convert ((((vd s u).mul (vd x u).sin).add ((vd c u).mul (vd x u).cos)).sub_const 1) using 1 <;> try rfl
    unfold ds dc
    ring
  have ep : 0 ≤ 2*e := by linarith [epos]
  have h1 := mvt ep df (fun u hu => twoterms (bounds u hu).1 (bounds u hu).2
    (abs_cos_le_one _) (by rw [abs_neg]; exact abs_sin_le_one _)) t ht
  have h2 := mvt ep dg (fun u hu => twoterms (bounds u hu).1 (bounds u hu).2
    (abs_sin_le_one _) (abs_cos_le_one _)) t ht

  have tri (z w : ℝ) : |z-w| ≤ 2*e → |w| ≤ b → |z| ≤ 2*e+b := by
    intro h k; simpa using (abs_add_le (z-w) w).trans (add_le_add h k)
  exact ⟨tri _ _ h1 start.1,tri _ _ h2 start.2⟩

def ready (x s c l j : P) :=
  okTrig [0,x.headD 0] l j ∧ l.headD 0 = 0 ∧ j.headD 0 = D ∧
  total l = s.headD 0 ∧ total j = c.headD 0 ∧ okTrig x s c
instance (x s c l j : P) : Decidable (ready x s c l j) := by unfold ready;infer_instance
theorem trig (x s c l j : P) (h : ready x s c l j) (t : ℝ) (ht : t ∈ I) :
    |val s t - sin (val x t)| ≤ 8*e ∧ |val c t - cos (val x t)| ≤ 8*e := by
  obtain ⟨h1,hl,hj,el,ej,h2⟩ := h
  have aux := rotate _ _ _ h1 (b := 0) (by
    rw [startVal,startVal,startVal,hl,hj]
    norm_num [frame,aa,bb,D]) 1 (Set.right_mem_Icc.mpr zero_le_one)
  rw [endVal,endVal,endVal,el,ej] at aux
  simp only [total,add_zero,zero_add] at aux
  have rot := rotate _ _ _ h2 (b := 2*e) (by rw [startVal,startVal,startVal]; exact aux) t ht
  generalize val x t = a, val s t = y, val c t = z at *
  obtain ⟨ha,hb⟩ := rot
  have H (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
      |aa a y z * u + bb a y z * v| ≤ 8*e := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hu).trans ha)
      ((mul_le_of_le_one_right (abs_nonneg _) hv).trans hb)).trans (by linarith)
  constructor
  · convert H _ _ (abs_cos_le_one a) (abs_sin_le_one a) using 2
    unfold aa bb
    linear_combination -y * sin_sq_add_cos_sq a
  · convert H (-sin a) _ (by rw [abs_neg];exact abs_sin_le_one _) (abs_cos_le_one a) using 2
    unfold aa bb
    linear_combination -z * sin_sq_add_cos_sq a
end
end Step

namespace Step
open OpenProblems.QEDM045
noncomputable section
set_option maxHeartbeats 1000000
lemma abc_lipschitz : LipschitzWith 2 abc := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro v w
  have hcoord : ∀ j : Fin 3, |v j - w j| ≤ dist v w := by
    intro j
    simpa [Real.dist_eq] using dist_le_pi_dist v w j
  change dist (abc v) (abc w) ≤ (2 : ℝ) * dist v w
  rw [dist_pi_le_iff (by positivity : 0 ≤ (2 : ℝ) * dist v w)]
  intro i
  fin_cases i <;> simp [abc, Real.dist_eq]
  · have h1 := Real.abs_sin_sub_sin_le (v 2) (w 2)
    have h2 := Real.abs_cos_sub_cos_le (v 1) (w 1)
    have h1' : |v 2 - w 2| ≤ dist v w := hcoord 2
    have h2' : |v 1 - w 1| ≤ dist v w := hcoord 1
    have hsum := abs_add_le (Real.sin (v 2) - Real.sin (w 2))
      (Real.cos (v 1) - Real.cos (w 1))
    have heq : Real.sin (v 2) + Real.cos (v 1) - (Real.sin (w 2) + Real.cos (w 1))
        = (Real.sin (v 2) - Real.sin (w 2)) + (Real.cos (v 1) - Real.cos (w 1)) := by ring
    rw [heq]
    linarith
  · have h1 := Real.abs_sin_sub_sin_le (v 0) (w 0)
    have h2 := Real.abs_cos_sub_cos_le (v 2) (w 2)
    have h1' : |v 0 - w 0| ≤ dist v w := hcoord 0
    have h2' : |v 2 - w 2| ≤ dist v w := hcoord 2
    have hsum := abs_add_le (Real.sin (v 0) - Real.sin (w 0))
      (Real.cos (v 2) - Real.cos (w 2))
    have heq : Real.sin (v 0) + Real.cos (v 2) - (Real.sin (w 0) + Real.cos (w 2))
        = (Real.sin (v 0) - Real.sin (w 0)) + (Real.cos (v 2) - Real.cos (w 2)) := by ring
    rw [heq]
    linarith
  · have h1 := Real.abs_sin_sub_sin_le (v 1) (w 1)
    have h2 := Real.abs_cos_sub_cos_le (v 0) (w 0)
    have h1' : |v 1 - w 1| ≤ dist v w := hcoord 1
    have h2' : |v 0 - w 0| ≤ dist v w := hcoord 0
    have hsum := abs_add_le (Real.sin (v 1) - Real.sin (w 1))
      (Real.cos (v 0) - Real.cos (w 0))
    have heq : Real.sin (v 1) + Real.cos (v 0) - (Real.sin (w 1) + Real.cos (w 0))
        = (Real.sin (v 1) - Real.sin (w 1)) + (Real.cos (v 0) - Real.cos (w 0)) := by ring
    rw [heq]
    linarith

lemma lip (x y : R3) : ‖abc x - abc y‖ ≤ 2 * ‖x-y‖ := by
  simpa [dist_eq_norm] using abc_lipschitz.dist_le_mul x y

lemma stability {f g : ℝ → R3} {b : ℝ}
    (df : ∀ x, HasDerivAt f (g x) x) (z : f 0 = 0)
    (h : ∀ x ∈ I, ‖g x‖ ≤ b + 0.502*‖f x‖)
    (t : ℝ) (ht : t ∈ I) : ‖f t‖ ≤ 2.1*b := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  obtain ⟨m,hm,mx⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) cf.norm.continuousOn
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (fun x _ => (df x).hasDerivWithinAt)
    (C := b+0.502*‖f m‖) (fun x hx => (h x hx).trans (by
      have hx' : ‖f x‖ ≤ ‖f m‖ := mx hx
      linarith))
    (convex_Icc (0:ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) hm
  rw [z,sub_zero,Real.norm_eq_abs,sub_zero,abs_of_nonneg hm.1] at H
  have hm' := H.trans (mul_le_of_le_one_right ((norm_nonneg _).trans (h m hm)) hm.2)
  exact (show ‖f t‖ ≤ ‖f m‖ from mx ht).trans (by linarith [norm_nonneg (f m)])

variable {Φ : ℝ → R3 → R3}
lemma trajectory (hf : IsABCFlow Φ) (h : ℝ) (p : R3) (t : ℝ) :
    HasDerivAt (fun s => Φ (h*s) p) (h • abc (Φ (h*t) p)) t := by
  convert (((hf p).2 (h*t)).scomp t ((hasDerivAt_id' t).const_mul h)) using 1 <;> first | rfl | simp

abbrev Triple := Fin 3 → P
def curve (x : Triple) (t : ℝ) : R3 := fun i => val (x i) t
def slope (x : Triple) (t : ℝ) : R3 := fun i => val (dx (x i)) t
def certify (H : ℤ) (x s c l j : Triple) :=
  ∀ i : Fin 3, ready (x i) (s i) (c i) (l i) (j i) ∧
    good (x i) [H] (plus (s (i-1)) (c (i+1)))
instance (H : ℤ) (x s c l j : Triple) : Decidable (certify H x s c l j) := by
  unfold certify; infer_instance

lemma approximate (hf : IsABCFlow Φ) (H : ℤ) (x s c l j : Triple)
    (ok : certify H x s c l j) (h : ℝ) (heq : h = (H:ℝ)/D)
    (hh : h ∈ Set.Icc (0:ℝ) (0.251)) :
    ‖Φ h (curve x 0) - curve x 1‖ ≤ 11*e := by
  let F := fun t => Φ (h*t) (curve x 0)
  have dv (t : ℝ) : HasDerivAt (curve x) (slope x t) t :=
    hasDerivAt_pi.mpr fun i => vd (x i) t
  have approx (t : ℝ) (ht : t ∈ I) : ‖slope x t - h • abc (curve x t)‖ ≤ 5.1*e := by
    rw [pi_norm_le_iff_of_nonneg (by linarith [epos] : 0 ≤ 5.1*e)]
    intro i
    have A := closeD _ _ _ (ok i).2 ht
    rw [show val [H] t = h by simp [val,ev,heq],
      show val (plus (s (i-1)) (c (i+1))) t = val (s (i-1)) t + val (c (i+1)) t
        by simp [val,ep,add_div]] at A
    have S := (trig _ _ _ _ _ (ok (i-1)).1 _ ht).1
    have C := (trig _ _ _ _ _ (ok (i+1)).1 _ ht).2
    have eq : abc (curve x t) i =
        Real.sin (val (x (i-1)) t) + Real.cos (val (x (i+1)) t) := by
      fin_cases i <;> rfl
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,eq,Real.norm_eq_abs]
    have hg := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add S C)) hh.1
    rw [← abs_of_nonneg hh.1,← abs_mul] at hg
    have lim := mul_le_mul_of_nonneg_right hh.2 (show 0 ≤ 8*e+8*e by linarith [epos])
    rw [abs_of_nonneg hh.1] at hg
    change |val (dx (x i)) t - _| ≤ _
    rw [abs_le] at A ⊢
    have K := abs_le.mp (hg.trans lim)
    constructor <;> linarith [epos]
  have bound (t : ℝ) (ht : t ∈ I) :
      ‖h • abc (F t) - slope x t‖ ≤ 5.1*e + 0.502*‖F t - curve x t‖ := by
    have J := dist_triangle (h • abc (F t)) (h • abc (curve x t)) (slope x t)
    simp only [dist_eq_norm] at J
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hh.1,
      norm_sub_rev (h • abc (curve x t))] at J
    have M := mul_le_mul hh.2 (lip (F t) (curve x t)) (norm_nonneg _) (by norm_num)
    linarith [approx t ht]
  have R := stability (f := fun t => F t - curve x t) (g := fun t => h • abc (F t) - slope x t)
    (fun t => (trajectory hf h _ t).sub (dv t)) (by simp [F,(hf _).1]) bound 1
    (Set.right_mem_Icc.mpr zero_le_one)
  simp only [F,mul_one] at R
  linarith [epos]
end
end Step

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

namespace Step
open OpenProblems.QEDM045
noncomputable section
set_option maxHeartbeats 1500000
def mix (u v : ℝ) (p a b : R3) := p + u • (a-p) + v • (b-p)
def mix1 (u v p a b : ℝ) := p + u*(a-p) + v*(b-p)
def r : ℝ := 1/10^7
theorem rpos : 0 < r := by norm_num [r]
theorem scale_le {u : ℝ} (hu : |u| ≤ 1) (p : R3) : ‖u • p‖ ≤ ‖p‖ := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) hu
lemma mixNear {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (p a b : R3) :
    ‖mix u v p a b-p‖ ≤ ‖a-p‖+‖b-p‖ := by
  rw [show mix u v p a b-p=v • (b-p)+u • (a-p) by unfold mix; abel]
  exact (norm_add_le _ _).trans (add_le_add (scale_le hv _) (scale_le hu _)) |>.trans (le_of_eq (add_comm _ _))
lemma scalarTaylor (f g : ℝ → ℝ) (df : ∀ a, HasDerivAt f (g a) a)
    (lg : ∀ a b, |g a-g b| ≤ |a-b|) (x y : ℝ) (sm : |y-x| ≤ 2.4*r) :
    |f y - f x - g x*(y-x)| ≤ 6*e := by
  let z := fun t : ℝ => x + t*(y-x)
  have dz (t : ℝ) : HasDerivAt z (y-x) t := by
    simpa [z] using (((hasDerivAt_id' t).mul_const (y-x)).const_add x)
  have h := mvt (by linarith [epos] : 0 ≤ 6*e) (f := fun t => f (z t) - t*(g x*(y-x)))
    (g := fun t => g (z t)*(y-x) - 1*(g x*(y-x)))
    (fun t => ((df _).comp t (dz t)).sub ((hasDerivAt_id' _).mul_const _))
    (by
      intro t ht
      rw [one_mul,← sub_mul,abs_mul]
      have le : |z t - x| ≤ 2.4*r := by
        rw [show z t-x=t*(y-x) by unfold z;ring,abs_mul,abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans sm
      exact (mul_le_mul ((lg _ _).trans le) sm (abs_nonneg _) (by linarith [rpos] : 0 ≤ 2.4*r)).trans (by norm_num [r,e]))
    1 (Set.right_mem_Icc.mpr zero_le_one)
  simp [z] at h
  rw [sub_right_comm]; exact h
lemma scalarMix (f g : ℝ → ℝ) (df : ∀ a, HasDerivAt f (g a) a)
    (lg : ∀ a b, |g a-g b| ≤ |a-b|) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (p a b : ℝ) (ha : |a-p| ≤ 2.4*r) (hb : |b-p| ≤ 2.4*r) (hm : |mix1 u v p a b-p| ≤ 2.4*r) :
    |f (mix1 u v p a b) - mix1 u v (f p) (f a) (f b)| ≤ 18*e := by
  let err := fun x => f x - f p - g p*(x-p)
  have H (x t : ℝ) (ht : |t| ≤ 1) (hx : |x-p| ≤ 2.4*r) : |t*err x| ≤ 6*e := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (scalarTaylor f g df lg _ _ hx)
  have A := abs_le.mp (H a u hu ha)
  have B := abs_le.mp (H b v hv hb)
  have M := abs_le.mp (scalarTaylor f g df lg _ _ hm)
  unfold err at *
  unfold mix1 at *
  rw [abs_le]
  constructor <;> linarith

lemma fieldMix {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (p a b : R3)
    (ha : ‖a-p‖ ≤ 2.4*r/2) (hb : ‖b-p‖ ≤ 2.4*r/2) :
    ‖abc (mix u v p a b) - mix u v (abc p) (abc a) (abc b)‖ ≤ 36*e := by
  have hq (z : R3) (hz : ‖z-p‖ ≤ 2.4*r) (i : Fin 3) : |z i - p i| ≤ 2.4*r :=
    (show |z i - p i| ≤ ‖z-p‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (z-p) i).trans hz
  have hk (f g : ℝ → ℝ) (df : ∀ a, HasDerivAt f (g a) a)
      (lg : ∀ a b, |g a-g b| ≤ |a-b|) (i : Fin 3) :
      |f (mix u v p a b i) - mix1 u v (f (p i)) (f (a i)) (f (b i))| ≤ 18*e :=
    scalarMix f g df lg hu hv _ _ _ (hq a (by linarith [rpos]) i)
      (hq b (by linarith [rpos]) i) (hq (mix u v p a b) ((mixNear hu hv p a b).trans (by linarith)) i)
  rw [pi_norm_le_iff_of_nonneg (by linarith [epos] : 0 ≤ 36*e)]
  intro i
  have S := abs_le.mp (hk _ _ Real.hasDerivAt_sin Real.abs_cos_sub_cos_le (i-1))
  have C := abs_le.mp (hk _ _ Real.hasDerivAt_cos (by
    intro a b; simp only [neg_sub_neg,abs_sub_comm (Real.sin b)];exact Real.abs_sin_sub_sin_le a b) (i+1))
  have formula (z : R3) : abc z i = Real.sin (z (i-1))+Real.cos (z (i+1)) := by fin_cases i <;> rfl
  rw [Real.norm_eq_abs,Pi.sub_apply,formula]
  change |_ - mix1 u v (abc p i) (abc a i) (abc b i)| ≤ _
  rw [formula,formula,formula,abs_le]
  unfold mix1 at *
  constructor <;> linarith
end
end Step

namespace Step
open OpenProblems.QEDM045
noncomputable section
set_option maxHeartbeats 1500000

lemma bound (Φ : ℝ → R3 → R3) (h : IsABCFlow Φ) (t : ℝ) (ht : 0 ≤ t) (x y : R3) :
    dist (Φ t x) (Φ t y) ≤ dist x y * Real.exp (2*t) := by
  have ct (z : R3) : Continuous (fun a => Φ a z) :=
    continuous_iff_continuousAt.mpr fun a => ((h z).2 a).continuousAt
  have H := dist_le_of_trajectories_ODE (v := fun _ => abc) (K := 2)
    (f := fun a => Φ a x) (g := fun a => Φ a y) (a := 0) (b := t) (δ := dist x y)
    (fun _ => abc_lipschitz) (ct x).continuousOn (fun a _ => ((h x).2 a).hasDerivWithinAt)
    (ct y).continuousOn (fun a _ => ((h y).2 a).hasDerivWithinAt)
    (by rw [(h x).1,(h y).1]) t ⟨ht,le_rfl⟩
  simpa using H

lemma nearFlow {Φ : ℝ → R3 → R3} (hf : IsABCFlow Φ) (p a : R3)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (0.251)) : ‖Φ t a - Φ t p‖ ≤ 2.1 * ‖a-p‖ := by
  have H := bound Φ hf t ht.1 a p
  rw [dist_eq_norm,dist_eq_norm] at H
  have E := Real.exp_bound_div_one_sub_of_interval (show 0 ≤ 2*t by linarith [ht.1])
    (show 2*t < 1 by linarith [ht.2])
  have G : Real.exp (2*t) ≤ 2.1 := E.trans (by
    rw [div_le_iff₀ (by linarith [ht.2] : 0 < 1-2*t)]
    linarith [ht.2])
  exact H.trans ((mul_le_mul_of_nonneg_left G (norm_nonneg _)).trans (le_of_eq (mul_comm _ _)))

lemma flowMix {Φ : ℝ → R3 → R3} (hf : IsABCFlow Φ) {u v : ℝ}
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (p a b : R3) (ha : ‖a-p‖ ≤ 0.55*r)
    (hb : ‖b-p‖ ≤ 0.55*r) (h : ℝ) (hh : h ∈ Set.Icc (0:ℝ) (0.251)) :
    ‖Φ h (mix u v p a b) - mix u v (Φ h p) (Φ h a) (Φ h b)‖ ≤ 21*e := by
  let X := mix u v p a b
  let F := fun t => Φ (h*t)
  let Y := fun t => mix u v (F t p) (F t a) (F t b)
  let Z := fun t => mix u v (abc (F t p)) (abc (F t a)) (abc (F t b))
  have df (t : ℝ) : HasDerivAt (fun t => F t X - Y t) (h • (abc (F t X) - Z t)) t := by
    have dp := trajectory hf h p t
    have da := trajectory hf h a t
    have db := trajectory hf h b t
    convert (trajectory hf h X t).sub ((dp.add ((da.sub dp).const_smul u)).add
      ((db.sub dp).const_smul v)) using 1 <;> try rfl
    simp only [F,Z,mix,smul_add,smul_sub,smul_comm h u,smul_comm h v]
  have lim (t : ℝ) (ht : t ∈ I) :
      ‖h • (abc (F t X) - Z t)‖ ≤ 9.1*e + 0.502*‖F t X - Y t‖ := by
    have time : h*t ∈ Set.Icc (0:ℝ) (0.251) :=
      ⟨mul_nonneg hh.1 ht.1,(mul_le_of_le_one_right hh.1 ht.2).trans hh.2⟩
    have mixb : ‖abc (Y t) - Z t‖ ≤ 36*e := fieldMix hu hv _ _ _
      ((nearFlow hf _ _ _ time).trans (by linarith [rpos])) ((nearFlow hf _ _ _ time).trans (by linarith [rpos]))
    have tri := dist_triangle (abc (F t X)) (abc (Y t)) (Z t)
    simp only [dist_eq_norm] at tri
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hh.1]
    linarith [epos,lip (F t X) (Y t),mul_le_mul_of_nonneg_right hh.2 (norm_nonneg (abc (F t X)-Z t))]
  have zero : F 0 X - Y 0 = 0 := by
    simp only [F,Y,mul_zero,(hf _).1]
    exact sub_self _
  have H := stability df zero lim 1 (Set.right_mem_Icc.mpr zero_le_one)
  simp only [F,Y,X,mul_one] at H
  linarith [epos]

lemma mixError {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (p a b x y z : R3)
    (hp : ‖p-x‖ ≤ 11*e) (ha : ‖a-y‖ ≤ 11*e) (hb : ‖b-z‖ ≤ 11*e) :
    ‖mix u v p a b - mix u v x y z‖ ≤ 55*e := by
  have eq : mix u v p a b - mix u v x y z =
      (p-x) + u • ((a-y)-(p-x)) + v • ((b-z)-(p-x)) := by
    simp only [mix,smul_sub]; abel
  rw [eq]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (scale_le hv _)).trans
  linarith [scale_le hu ((a-y)-(p-x)),norm_sub_le (a-y) (p-x),norm_sub_le (b-z) (p-x)]
end
end Step

namespace Step
open OpenProblems.QEDM045
noncomputable section
def dot (m x : R3) : ℝ := m 0*x 0 + m 1*x 1 + m 2*x 2
def size (m : R3) := |m 0|+|m 1|+|m 2|
lemma coord (x : R3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa using norm_le_pi_norm x i
lemma dsub (m x y : R3) : dot m (x-y) = dot m x-dot m y := by
  simp only [dot,Pi.sub_apply];ring
lemma dbound (m x : R3) : |dot m x| ≤ size m * ‖x‖ := by
  unfold dot size
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul,add_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (coord x 0) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (coord x 1) (abs_nonneg _)))
    (mul_le_mul_of_nonneg_left (coord x 2) (abs_nonneg _))
lemma dotMix (m p a b d : R3) (u v : ℝ) :
    dot m (mix u v p a b - d) =
    dot m (p-d) + u*dot m (a-p) + v*dot m (b-p) := by
  simp only [mix,dot,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def rowTest (m p a b d : R3) (s t δ : ℝ) :=
  |dot m (p-d)| + |dot m (a-p)-s| + |dot m (b-p)-t| ≤ δ

lemma rowCtrl {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) {m p a b d : R3} {s t δ : ℝ}
    (ok : rowTest m p a b d s t δ) (x : R3) (er : ‖x - mix u v p a b‖ ≤ 76*e) :
    |dot m (x-d) - (u*s+v*t)| ≤ size m * (76*e) + δ := by
  have H (a : ℝ) {b : ℝ} (hb : |b| ≤ 1) : |b*a| ≤ |a| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hb
  have tri := (abs_add_le (dot m (p-d) + u*(dot m (a-p)-s)) (v*(dot m (b-p)-t))).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl (H _ hu))) (H _ hv)).trans ok)
  have D := (dbound m _).trans (mul_le_mul_of_nonneg_left er
    (show 0 ≤ size m by unfold size; positivity))
  apply le_trans _ ((abs_add_le _ _).trans (add_le_add D tri))
  rw [dsub m x (mix u v p a b)]
  simp only [dsub,mix,dot,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact le_of_eq (congrArg abs (by ring))
end
end Step
namespace Step
open OpenProblems.QEDM045
noncomputable section
set_option maxHeartbeats 6000000

structure Rect where
  p : R3
  a : R3
  b : R3
  xrow : R3

def box (p a b : R3) : Set R3 :=
  {x | ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ x = p + u • a + v • b}

def Rect.region (R : Rect) := box R.p R.a R.b
def Rect.horizontal (R : Rect) (x : R3) := dot R.xrow (x - R.p)

def Link (Φ : ℝ → R3 → R3) (A B : Rect) (h : ℝ) : Prop :=
  ∃ F : R3 → R3, ContinuousOn F A.region ∧ ∀ x ∈ A.region,
    (A.horizontal x = -1 → B.horizontal (F x) ≤ -1) ∧
    (A.horizontal x = 1 → 1 ≤ B.horizontal (F x)) ∧
    (|B.horizontal (F x)| ≤ 1 → F x ∈ B.region) ∧
    ∃ t ∈ Set.Icc (h-r) (h+r), Φ t x = F x

lemma velClose {Φ : ℝ → R3 → R3} (hf : IsABCFlow Φ) (h : ℝ)
    (T : ℤ) (x0 s0 c0 l0 j0 : Triple)
    (p0 y0 vel : R3) (ok0 : certify T x0 s0 c0 l0 j0)
    (samp : ‖Φ h p0 - y0‖ ≤ 11*e) (end0 : curve x0 1 = y0)
    (velEq : ∀ i : Fin 3, vel i = val (s0 (i-1)) 1 + val (c0 (i+1)) 1) :
    ‖abc (Φ h p0) - vel‖ ≤ 38*e := by
  have aux : ‖abc y0 - vel‖ ≤ 16*e := by
    rw [pi_norm_le_iff_of_nonneg (by linarith [epos] : 0 ≤ 16*e)]
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs,velEq,← end0]
    have eq : abc (curve x0 1) i =
      Real.sin (val (x0 (i-1)) 1) + Real.cos (val (x0 (i+1)) 1) := by fin_cases i <;> rfl
    rw [eq,abs_le]
    have E := Set.right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
    have H := abs_le.mp (trig _ _ _ _ _ (ok0 (i-1)).1 1 E).1
    have G := abs_le.mp (trig _ _ _ _ _ (ok0 (i+1)).1 1 E).2
    constructor <;> linarith
  have K := dist_triangle (abc (Φ h p0)) (abc y0) vel
  simp only [dist_eq_norm] at K
  linarith [lip (Φ h p0) y0,samp]

lemma speed (x : R3) : ‖abc x‖ ≤ 2 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  intro i
  rw [Real.norm_eq_abs,show abc x i = Real.sin (x (i-1))+Real.cos (x (i+1)) by fin_cases i <;> rfl]
  exact (abs_add_le _ _).trans ((add_le_add (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)).trans (by norm_num))

lemma move {Φ : ℝ → R3 → R3} (hf : IsABCFlow Φ) (x : R3) (s t : ℝ) :
    ‖Φ t x - Φ s x‖ ≤ 2*|t-s| := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun a => Φ a x) (f' := fun a => abc (Φ a x))
    (fun a _ => ((hf x).2 a).hasDerivWithinAt) (fun _ _ => speed _)
    (convex_univ) (Set.mem_univ s) (Set.mem_univ t)


open Classical
theorem verify (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ)
    (p0 inA inB ix dst b0 b1 mx b2 my mz p1 p2 y0 y1 y2 vel : R3) (h : ℝ)
    (H : 0 < h-r ∧ h+r < 0.251)
    (samp0 : ‖Φ h p0 - y0‖ ≤ 11*e) (samp1 : ‖Φ h p1 - y1‖ ≤ 11*e)
    (samp2 : ‖Φ h p2 - y2‖ ≤ 11*e)
    (vc : ‖abc (Φ h p0) - vel‖ ≤ 38*e)
    (tiny1 : ‖p1 - p0‖ ≤ 0.55*r) (tiny2 : ‖p2 - p0‖ ≤ 0.55*r)
    (checkmx : rowTest mx y0 y1 y2 dst 1.027 0 0.008 ∧ size mx ≤ 7000000000 ∧ |dot mx vel| ≤ 1)
    (checkmy : rowTest my y0 y1 y2 dst 0 0.974 0.008 ∧ size my ≤ 7000000000 ∧ |dot my vel| ≤ 1)
    (checkmz : rowTest mz y0 y1 y2 dst 0 0 (3/10^8) ∧ size mz ≤ 2 ∧ 0.37 ≤ dot mz vel)
    (e1 : p1 - p0 = inA) (e2 : p2 - p0 = inB)
    (horiz : ∀ u v : ℝ, dot ix (mix u v p0 p1 p2 - p0) = u)
    (recover : ∀ x : R3, x = dot mx x • b0 + dot my x • b1 + dot mz x • b2) :
    Link Φ ⟨p0,inA,inB,ix⟩ ⟨dst,b0,b1,mx⟩ h := by
  change ∃ F : R3 → R3, ContinuousOn F (box p0 inA inB) ∧
    ∀ x ∈ box p0 inA inB,
      (dot ix (x-p0) = -1 → dot mx (F x-dst) ≤ -1) ∧
      (dot ix (x-p0) = 1 → 1 ≤ dot mx (F x-dst)) ∧
      (|dot mx (F x-dst)| ≤ 1 → F x ∈ box dst b0 b1) ∧
      ∃ t ∈ Set.Icc (h-r) (h+r), Φ t x = F x
  have inCoords (u v : ℝ) : mix u v p0 p1 p2 = p0 + u • inA + v • inB := by rw [mix,e1,e2]
  have hlim : h ∈ Set.Icc (0:ℝ) (0.251) := by constructor <;> linarith [rpos]
  let source : Set R3 := {x | ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ x = mix u v p0 p1 p2}
  let window := Set.Icc (h-r) (h+r)
  have hmem : h ∈ window := by unfold window; constructor <;> linarith [rpos]
  have limits (t : ℝ) (ht : t ∈ window) : t ∈ Set.Icc (0:ℝ) (0.251) := by

    exact ⟨H.1.le.trans ht.1,ht.2.trans H.2.le⟩


  have sampleMix {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
      ‖Φ h (mix u v p0 p1 p2) - mix u v y0 y1 y2‖ ≤ 76*e := by
    have H := dist_triangle (Φ h (mix u v p0 p1 p2))
      (mix u v (Φ h p0) (Φ h p1) (Φ h p2)) (mix u v y0 y1 y2)
    simp only [dist_eq_norm] at H
    linarith [flowMix hf hu hv p0 p1 p2 tiny1 tiny2 h hlim,
      mixError hu hv _ _ _ _ _ _ (samp0) (samp1) (samp2)]

  have tube (x : R3) (hx : x ∈ source) (t : ℝ) (ht : t ∈ window) :
      ‖abc (Φ t x) - vel‖ ≤ 1/10^6 := by
    have small : ‖x-p0‖ ≤ 1.1*r := by
      obtain ⟨u,v,hu,hv,rfl⟩ := hx
      exact (mixNear hu hv _ _ _).trans (by linarith [tiny1,tiny2])
    have diff : |t-h| ≤ r := by rw [abs_le];constructor <;> linarith [ht.1,ht.2]
    have A := dist_triangle (Φ t x) (Φ h x) (Φ h p0)
    have B := dist_triangle (abc (Φ t x)) (abc (Φ h p0)) vel
    simp only [dist_eq_norm] at A B
    have K : 9*r+38*e ≤ 1/10^6 := by norm_num [r,e]
    linarith [lip (Φ t x) (Φ h p0),move hf x h t,nearFlow hf p0 x h hlim,vc,rpos]

  have rowSpeed (x : R3) (hx : x ∈ source)
      (m : R3) (sm : size m ≤ 7000000000) (sv : |dot m vel| ≤ 1) (t : ℝ) (ht : t ∈ window) :
      |dot m (abc (Φ t x))| ≤ 7001 := by
    have H := (dbound m _).trans (mul_le_mul sm (tube x hx t ht) (norm_nonneg _) (by norm_num))
    rw [dsub,abs_le] at H
    rw [abs_le] at sv ⊢
    constructor <;> linarith

  have normalSpeed (x : R3) (hx : x ∈ source)
      (t : ℝ) (ht : t ∈ window) : 1/3 ≤ dot mz (abc (Φ t x)) := by
    have H := (dbound mz _).trans (mul_le_mul checkmz.2.1 (tube x hx t ht) (norm_nonneg _) (by norm_num))
    rw [dsub,abs_le] at H
    linarith [checkmz.2.2]
  let view (x m : R3) (t : ℝ) := dot m (Φ t x - dst)

  have dv (x m : R3) (t : ℝ) :
      HasDerivAt (view x m) (dot m (abc (Φ t x))) t := by
    have c (i : Fin 3) := ((hasDerivAt_pi.mp ((hf x).2 t) i).sub_const (dst i)).const_mul (m i)
    exact ((c 0).add (c 1)).add (c 2)

  have rise (x : R3) (hx : x ∈ source) (s t : ℝ)
      (hs : s ∈ window) (ht : t ∈ window) (st : s ≤ t) :
      (t-s)/3 ≤ view x mz t - view x mz s := by
    rcases st.eq_or_lt with eq|lt
    · subst t; simp
    obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope _ _ lt
      (fun u _ => (dv x mz u).continuousAt.continuousWithinAt) (fun u _ => dv x mz u)
    have bound := normalSpeed x hx c ⟨hs.1.trans hc.1.le,hc.2.le.trans ht.2⟩
    rw [e,le_div_iff₀ (sub_pos.mpr lt)] at bound
    linarith

  have along (x : R3) (hx : x ∈ source)
      (m : R3) (sm : size m ≤ 7000000000) (sv : |dot m vel| ≤ 1)
      (t : ℝ) (ht : t ∈ window) : |view x m t - view x m h| ≤ 0.001 := by
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := view x m) (f' := fun a => dot m (abc (Φ a x)))
      (fun a _ => (dv x m a).hasDerivWithinAt)
      (C := 7001) (fun a ha => by rw [Real.norm_eq_abs]; exact rowSpeed x hx m sm sv a ha)
      (convex_Icc _ _) hmem ht
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at H
    have diff : |t-h| ≤ r := by rw [abs_le];constructor <;> linarith [ht.1,ht.2]
    exact H.trans ((mul_le_mul_of_nonneg_left diff (by norm_num : (0:ℝ) ≤ 7001)).trans (by norm_num [r]))

  have rootExists (x : R3) (hx : x ∈ source) :
      ∃ t ∈ window, view x mz t = 0 := by
    have lim : |view x mz h| ≤ 3.1/10^8 := by
      obtain ⟨u,v,hu,hv,rfl⟩ := hx
      have H := rowCtrl hu hv checkmz.1 _ (sampleMix hu hv)
      simp only [mul_zero,add_zero,sub_zero] at H
      exact H.trans (by unfold e; linarith [checkmz.2.1])
    have ord : h-r ≤ h+r := by linarith [rpos]
    have lo := rise x hx _ _ (Set.left_mem_Icc.mpr ord) hmem hmem.1
    have hi := rise x hx _ _ hmem (Set.right_mem_Icc.mpr ord) hmem.2
    refine intermediate_value_Icc ord
      (f := view x mz) (fun u _ => (dv x mz u).continuousAt.continuousWithinAt) ?_
    rw [abs_le] at lim
    change 0 ∈ Set.Icc _ _
    unfold r at lo hi ⊢
    constructor <;> linarith

  have timeControl (x : R3) (hx : x ∈ source)
      (s t : ℝ) (hs : s ∈ window) (ht : t ∈ window) :
      |t-s| ≤ 3*|view x mz t - view x mz s| := by
    rcases le_total s t with l|l
    · rw [abs_of_nonneg (sub_nonneg.mpr l)]
      linarith [rise x hx _ _ hs ht l, le_abs_self (view x mz t - view x mz s)]
    · rw [abs_of_nonpos (sub_nonpos.mpr l)]
      linarith [rise x hx _ _ ht hs l, neg_le_abs (view x mz t - view x mz s)]

  let τ (x : R3) :=
    if hh : x ∈ source then (rootExists x hh).choose else 0
  have hits {x : R3} (hx : x ∈ source) :
      τ x ∈ window ∧ view x mz (τ x) = 0 := by
    unfold τ; rw [dif_pos hx]
    exact (rootExists x hx).choose_spec

  have timeLip {x y : R3} (hx : x ∈ source) (hy : y ∈ source) :
      |τ x - τ y| ≤ 13*‖x-y‖ := by
    obtain ⟨s,es⟩ := hits hx
    obtain ⟨t,et⟩ := hits hy
    have H := timeControl x hx _ _ t s
    have G := (dbound mz _).trans (mul_le_mul checkmz.2.1
      (nearFlow hf y x _ (limits _ t)) (norm_nonneg _) (by norm_num))
    rw [show dot mz (Φ (τ y) x - Φ (τ y) y) =
      view x mz (τ y) - view y mz (τ y) by simp [view,dsub],et,sub_zero] at G
    rw [es,zero_sub,abs_neg] at H
    linarith [norm_nonneg (x-y)]

  let hit (x : R3) := Φ (τ x) x
  have continuousHit : ContinuousOn (hit) source := by
    apply LipschitzOnWith.continuousOn (K := 29)
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have tri := dist_triangle (hit x) (Φ (τ y) x) (hit y)
    unfold hit at tri ⊢
    simp only [dist_eq_norm] at tri ⊢
    norm_num
    linarith [nearFlow hf y x _ (limits _ (hits hy).1),move hf x (τ y) (τ x),timeLip hx hy,norm_nonneg (x-y)]
  have sourceBox : box p0 inA inB = source := by
    ext x; simp only [source,box,Set.mem_ofPred_eq,inCoords]

  rw [sourceBox]
  refine ⟨hit,continuousHit,?_⟩
  intro x hx
  obtain ⟨ht,root⟩ := hits hx
  have offX := along x hx mx checkmx.2.1 checkmx.2.2 _ ht
  have offY := along x hx my checkmy.2.1 checkmy.2.2 _ ht
  obtain ⟨u,v,hu,hv,eq⟩ := hx
  have X : |view x mx h - (u*1.027+v*0)| ≤ 0.014 := by
    rw [eq]
    exact (rowCtrl hu hv checkmx.1 _ (sampleMix hu hv)).trans
      (by unfold e; linarith [checkmx.2.1])
  have Y : |view x my h - (u*0+v*0.974)| ≤ 0.014 := by
    rw [eq]
    exact (rowCtrl hu hv checkmy.1 _ (sampleMix hu hv)).trans
      (by unfold e; linarith [checkmy.2.1])
  have inU : dot ix (x-p0) = u := by rw [eq,horiz]
  have outV : |dot my (hit x - dst)| ≤ 1 := by
    change |view x my (τ x)| ≤ 1
    rw [abs_le] at Y offY hv ⊢
    constructor <;> linarith
  rw [abs_le] at X offX
  refine ⟨?_,?_,?_,τ x,ht,rfl⟩
  · intro hu'
    change view x mx (τ x) ≤ -1
    linarith
  · intro hu'
    change 1 ≤ view x mx (τ x)
    linarith
  · intro ux
    refine ⟨_,_,ux,outV,?_⟩
    have H := recover (hit x-dst)
    change dot mz (hit x-dst) = 0 at root
    rw [root,zero_smul,add_zero] at H
    exact sub_eq_iff_eq_add'.mp H |>.trans (by abel)

end
end Step
namespace Step
open OpenProblems.QEDM045
noncomputable section
set_option maxHeartbeats 2000000

private lemma cutArc (g : ℝ → ℝ) (a b : ℝ) (ab : a ≤ b)
    (cg : ContinuousOn g (Set.Icc a b)) (left : g a ≤ -1) (right : 1 ≤ g b) :
    ∃ l r, l ≤ r ∧ Set.Icc l r ⊆ Set.Icc a b ∧ g l = -1 ∧ g r = 1 ∧
      ∀ t ∈ Set.Icc l r, |g t| ≤ 1 := by
  have level (c : ℝ) : IsCompact (Set.Icc a b ∩ g ⁻¹' {c}) :=
    isCompact_Icc.inter_right (cg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      |>.of_isClosed_subset (cg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
        (fun x hx => ⟨hx.1,hx⟩)
  obtain ⟨v,hv,ev⟩ := intermediate_value_Icc ab cg (show (1:ℝ) ∈ Set.Icc (g a) (g b) from ⟨by linarith,right⟩)
  obtain ⟨r,hr,first⟩ := (level 1).exists_isLeast ⟨v,hv,ev⟩
  have er : g r = 1 := hr.2
  have ar := hr.1.1
  have rb := hr.1.2
  have ca := cg.mono (Set.Icc_subset_Icc le_rfl rb)
  obtain ⟨w,hw,ew⟩ := intermediate_value_Icc ar ca (show (-1:ℝ) ∈ Set.Icc (g a) (g r) from ⟨left,by linarith⟩)
  obtain ⟨l,hl,last⟩ := ((level (-1)).inter_right (isClosed_Iic (a := r))).exists_isGreatest
    ⟨w,⟨⟨hw.1,hw.2.trans rb⟩,ew⟩,hw.2⟩
  have lr : l ≤ r := hl.2
  have el : g l = -1 := hl.1.2
  have al := hl.1.1.1
  refine ⟨l,r,lr,Set.Icc_subset_Icc al rb,el,er,?_⟩
  rintro t ⟨lt,tr⟩
  rw [abs_le]
  constructor
  · by_contra! bad
    obtain ⟨s,hs,es⟩ := intermediate_value_Icc tr
      (cg.mono (Set.Icc_subset_Icc (al.trans lt) rb))
      (show (-1:ℝ) ∈ Set.Icc (g t) (g r) from ⟨bad.le,by linarith⟩)
    have sl : s ≤ l := last ⟨⟨⟨al.trans (lt.trans hs.1),hs.2.trans rb⟩,es⟩,hs.2⟩
    rw [le_antisymm hs.1 (sl.trans lt)] at bad
    linarith
  · by_contra! bad
    obtain ⟨s,hs,es⟩ := intermediate_value_Icc (al.trans lt)
      (cg.mono (Set.Icc_subset_Icc le_rfl (tr.trans rb)))
      (show (1:ℝ) ∈ Set.Icc (g a) (g t) from ⟨by linarith,bad.le⟩)
    have rs : r ≤ s := first ⟨⟨hs.1,hs.2.trans (tr.trans rb)⟩,es⟩
    rw [le_antisymm (tr.trans rs) hs.2] at bad
    linarith

private lemma flow_add (Φ : ℝ → R3 → R3) (hΦ : IsABCFlow Φ) (t s : ℝ) (x : R3) :
    Φ (t + s) x = Φ s (Φ t x) := by
  let f : ℝ → R3 := fun u => Φ (t + u) x
  let g : ℝ → R3 := fun u => Φ u (Φ t x)
  have hf : ∀ u : ℝ, HasDerivAt f (abc (f u)) u ∧ f u ∈ (Set.univ : Set R3) := by
    intro u
    refine ⟨?_, trivial⟩
    have hder := (hΦ x).2 (t + u)
    have hcomp := hder.comp_const_add t u
    simpa [f] using hcomp
  have hg : ∀ u : ℝ, HasDerivAt g (abc (g u)) u ∧ g u ∈ (Set.univ : Set R3) := by
    intro u
    refine ⟨?_, trivial⟩
    simpa [g] using (hΦ (Φ t x)).2 u
  have hv : ∀ u : ℝ, LipschitzOnWith (2 : NNReal) (fun y => abc y) (Set.univ : Set R3) := by
    intro u
    exact abc_lipschitz.lipschitzOnWith
  have hfun : f = g :=
    ODE_solution_unique_univ (v := fun _ y => abc y) (s := fun _ => Set.univ)
      (K := 2) (f := f) (g := g) hv hf hg (t₀ := 0)
      (by simpa [f, g] using (hΦ (Φ t x)).1.symm)
  have := congrFun hfun s
  simpa [f, g] using this


def Across (A : Rect) (γ : ℝ → R3) (a b : ℝ) : Prop :=
  a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) A.region ∧
  A.horizontal (γ a) = -1 ∧ A.horizontal (γ b) = 1

def Carries (Φ : ℝ → R3 → R3) (A B : Rect) (lo hi : ℝ) : Prop :=
  ∀ (γ : ℝ → R3) (a b : ℝ), Across A γ a b →
    ∃ (δ : ℝ → R3) (l u : ℝ), Set.Icc l u ⊆ Set.Icc a b ∧ Across B δ l u ∧
      ∀ t ∈ Set.Icc l u, ∃ s ∈ Set.Icc lo hi, Φ s (γ t) = δ t

variable {Φ : ℝ → R3 → R3} {A B C : Rect} {h a b c d : ℝ}
lemma Link.carry (step : Link Φ A B h) : Carries Φ A B (h-r) (h+r) := by
  obtain ⟨F,cf,edge⟩ := step
  rintro γ l u ⟨lu,cg,mg,gl,gu⟩
  have cv : Continuous B.horizontal := by unfold Rect.horizontal dot; fun_prop
  obtain ⟨j,k,jk,sub,left,right,mid⟩ := cutArc (B.horizontal ∘ F ∘ γ) l u lu
    (cv.comp_continuousOn (cf.comp cg mg)) ((edge _ (mg (Set.left_mem_Icc.mpr lu))).1 gl)
    ((edge _ (mg (Set.right_mem_Icc.mpr lu))).2.1 gu)
  exact ⟨F ∘ γ,j,k,sub,⟨jk,(cf.comp cg mg).mono sub,
    fun t ht => (edge _ (mg (sub ht))).2.2.1 (mid t ht),left,right⟩,
    fun t ht => (edge _ (mg (sub ht))).2.2.2⟩

lemma Carries.compose (hf : IsABCFlow Φ) (first : Carries Φ A B a b)
    (second : Carries Φ B C c d) : Carries Φ A C (a+c) (b+d) := by
  intro γ l u src
  obtain ⟨δ,i,j,ij,p,q⟩ := first γ l u src
  obtain ⟨ζ,k,m,km,s,t⟩ := second δ i j p
  refine ⟨ζ,k,m,km.trans ij,s,?_⟩
  intro x hx
  obtain ⟨t1,ht1,e1⟩ := q x (km hx)
  obtain ⟨t2,ht2,e2⟩ := t x hx
  exact ⟨t1+t2,⟨add_le_add ht1.1 ht2.1,add_le_add ht1.2 ht2.2⟩,
    by rw [flow_add Φ hf,e1,e2]⟩
end
end Step
namespace Step.P0
open OpenProblems.QEDM045
noncomputable section
def p0 : R3 := ![(2652839157010665/1125899906842624),(3476234512995255/2251799813685248),(7013353389009475/2251799813685248)]
def inA : R3 := ![(3518400145354931/1801439850948198400000000),(-6543738066638963/7205759403792793600000000),(-4572521526693703/3602879701896396800000000)]
def inB : R3 := ![(-3518400145354931/281474976710656000000000),(-4572521526693703/562949953421312000000000),(-6543738066638963/1125899906842624000000000)]
def ix : R3 := ![(118991097591502042793835043851402372801963334041600000000/472743923897766407709217346316139545827191290989),(-292701788427560751870858877709934261642450278809600000000/1418231771693299223127652038948418637481573872967),(-358683226600268816676179000657269799822835266355200000000/1418231771693299223127652038948418637481573872967)]
def src : Rect := ⟨p0,inA,inB,ix⟩
end
end Step.P0
namespace Step.P7
open OpenProblems.QEDM045
noncomputable section
def dst : R3 := ![(2953133279947539/1125899906842624),(988562549294023/1125899906842624),(3866194945988753/1125899906842624)]
def b0 : R3 := ![(77521600096787/18889465931478580854784),(3079438229041571/604462909807314587353088),(-5582622810463377/604462909807314587353088)]
def b1 : R3 := ![(-2799087280936993/1208925819614629174706176),(-8438825122193507/4835703278458516698824704),(-8821011046758131/154742504910672534362390528)]
def mx : R3 := ![(-104868828099858513792591693027220483524097911623254016000/11597828534983601135246821988771730779321599647173),(178462861898983480174227772247894029103935680591383494656/11597828534983601135246821988771730779321599647173),(-1203921388179036966767404392922452114663881545845072461824/11597828534983601135246821988771730779321599647173)]
def dest : Rect := ⟨dst,b0,b1,mx⟩
end
end Step.P7
open OpenProblems.QEDM045 Step
theorem carry0to7 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) : Carries Φ P0.src P7.dest (696121352766603367469/351843720888320000000) (696121915716556788781/351843720888320000000) := OpenProblems.QEDM045Aux.short_arc_0_8 Φ hf
namespace Step.P8
open OpenProblems.QEDM045
noncomputable section
def p0 : R3 := ![(2953133279947539/1125899906842624),(988562549294023/1125899906842624),(3866194945988753/1125899906842624)]
def inA : R3 := ![(77521600096787/18889465931478580854784),(3079438229041571/604462909807314587353088),(-5582622810463377/604462909807314587353088)]
def inB : R3 := ![(-2799087280936993/1208925819614629174706176),(-8438825122193507/4835703278458516698824704),(-8821011046758131/154742504910672534362390528)]
def ix : R3 := ![(-104868828099858513792591693027220483524097911623254016000/11597828534983601135246821988771730779321599647173),(178462861898983480174227772247894029103935680591383494656/11597828534983601135246821988771730779321599647173),(-1203921388179036966767404392922452114663881545845072461824/11597828534983601135246821988771730779321599647173)]
def src : Rect := ⟨p0,inA,inB,ix⟩
end
end Step.P8
namespace Step.P15
open OpenProblems.QEDM045
noncomputable section
def dst : R3 := ![(1307879222756669/281474976710656),(-5700511084572825/4503599627370496),(8656779566727713/4503599627370496)]
def b0 : R3 := ![(5454582764147405/1208925819614629174706176),(5118605420434265/2417851639229258349412352),(3260609066359035/1208925819614629174706176)]
def b1 : R3 := ![(-3886252210758117/9671406556917033397649408),(391523546405503/604462909807314587353088),(-6483997651984187/4835703278458516698824704)]
def mx : R3 := ![(30958789303788152077288983858299154068686073296674881536/203810810311088176869002310003938691709021968415),(26068182129367181787198578419180806576715400225736359936/203810810311088176869002310003938691709021968415),(3314872458563755601222751093599164293938827405278838784/203810810311088176869002310003938691709021968415)]
def dest : Rect := ⟨dst,b0,b1,mx⟩
end
end Step.P15
open OpenProblems.QEDM045 Step
theorem carry8to15 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) : Carries Φ P8.src P15.dest (696121352766603367469/351843720888320000000) (696121915716556788781/351843720888320000000) := OpenProblems.QEDM045Aux.short_arc_8_16 Φ hf
namespace Step.P16
open OpenProblems.QEDM045
noncomputable section
def p0 : R3 := ![(1307879222756669/281474976710656),(-5700511084572825/4503599627370496),(8656779566727713/4503599627370496)]
def inA : R3 := ![(5454582764147405/1208925819614629174706176),(5118605420434265/2417851639229258349412352),(3260609066359035/1208925819614629174706176)]
def inB : R3 := ![(-3886252210758117/9671406556917033397649408),(391523546405503/604462909807314587353088),(-6483997651984187/4835703278458516698824704)]
def ix : R3 := ![(30958789303788152077288983858299154068686073296674881536/203810810311088176869002310003938691709021968415),(26068182129367181787198578419180806576715400225736359936/203810810311088176869002310003938691709021968415),(3314872458563755601222751093599164293938827405278838784/203810810311088176869002310003938691709021968415)]
def src : Rect := ⟨p0,inA,inB,ix⟩
end
end Step.P16
namespace Step.P23
open OpenProblems.QEDM045
noncomputable section
def dst : R3 := ![(3198621104989757/562949953421312),(-1451745208411063/562949953421312),(400767021461783/281474976710656)]
def b0 : R3 := ![(3733335810060549/2417851639229258349412352),(292099241925959/75557863725914323419136),(1452966273573859/302231454903657293676544)]
def b1 : R3 := ![(5987520892975819/1208925819614629174706176),(3720767916411205/2417851639229258349412352),(-2167899342098999/9671406556917033397649408)]
def mx : R3 := ![(-140615965231836928276335933953032159066401032884147191808/6433850115771376929132177146954449702538938777399),(585500188845975288838337621460564894491321831106497478656/6433850115771376929132177146954449702538938777399),(912640635443394075608143235083121842610557748085937668096/6433850115771376929132177146954449702538938777399)]
def dest : Rect := ⟨dst,b0,b1,mx⟩
end
end Step.P23
open OpenProblems.QEDM045 Step
theorem carry16to23 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) : Carries Φ P16.src P23.dest (696121352766603367469/351843720888320000000) (696121915716556788781/351843720888320000000) := OpenProblems.QEDM045Aux.short_arc_16_24 Φ hf
namespace Step.P24
open OpenProblems.QEDM045
noncomputable section
def p0 : R3 := ![(3198621104989757/562949953421312),(-1451745208411063/562949953421312),(400767021461783/281474976710656)]
def inA : R3 := ![(3733335810060549/2417851639229258349412352),(292099241925959/75557863725914323419136),(1452966273573859/302231454903657293676544)]
def inB : R3 := ![(5987520892975819/1208925819614629174706176),(3720767916411205/2417851639229258349412352),(-2167899342098999/9671406556917033397649408)]
def ix : R3 := ![(-140615965231836928276335933953032159066401032884147191808/6433850115771376929132177146954449702538938777399),(585500188845975288838337621460564894491321831106497478656/6433850115771376929132177146954449702538938777399),(912640635443394075608143235083121842610557748085937668096/6433850115771376929132177146954449702538938777399)]
def src : Rect := ⟨p0,inA,inB,ix⟩
end
end Step.P24
namespace Step.P31
open OpenProblems.QEDM045
noncomputable section
def dst : R3 := ![(3094979016512435/562949953421312),(-2558732930008487/562949953421312),(1862665665009355/562949953421312)]
def b0 : R3 := ![(-5517751410787165/9671406556917033397649408),(4065328938268677/2417851639229258349412352),(7588424402852635/4835703278458516698824704)]
def b1 : R3 := ![(6979464808275491/4835703278458516698824704),(4799340993003879/1208925819614629174706176),(1285569888272373/302231454903657293676544)]
def mx : R3 := ![(-606551306368572596060362556870942419416073818095757557760/705469324417135221971664706219154084717978587033),(168118947803309688267460480505518413345299682690961768448/705469324417135221971664706219154084717978587033),(48906465277455555627511751236972859706749176838140985344/705469324417135221971664706219154084717978587033)]
def dest : Rect := ⟨dst,b0,b1,mx⟩
end
end Step.P31
open OpenProblems.QEDM045 Step
theorem carry24to31 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) : Carries Φ P24.src P31.dest (696121352766603367469/351843720888320000000) (696121915716556788781/351843720888320000000) := OpenProblems.QEDM045Aux.short_arc_24_32 Φ hf
namespace Step.P32
open OpenProblems.QEDM045
noncomputable section
def p0 : R3 := ![(3094979016512435/562949953421312),(-2558732930008487/562949953421312),(1862665665009355/562949953421312)]
def inA : R3 := ![(-5517751410787165/9671406556917033397649408),(4065328938268677/2417851639229258349412352),(7588424402852635/4835703278458516698824704)]
def inB : R3 := ![(6979464808275491/4835703278458516698824704),(4799340993003879/1208925819614629174706176),(1285569888272373/302231454903657293676544)]
def ix : R3 := ![(-606551306368572596060362556870942419416073818095757557760/705469324417135221971664706219154084717978587033),(168118947803309688267460480505518413345299682690961768448/705469324417135221971664706219154084717978587033),(48906465277455555627511751236972859706749176838140985344/705469324417135221971664706219154084717978587033)]
def src : Rect := ⟨p0,inA,inB,ix⟩
end
end Step.P32
namespace Step.P39
open OpenProblems.QEDM045
noncomputable section
def dst : R3 := ![(747834232008783/140737488355328),(-226241534505889/35184372088832),(2969653386606725/562949953421312)]
def b0 : R3 := ![(-2366775444955939/1208925819614629174706176),(-3427749829511657/38685626227668133590597632),(5883050630368603/9671406556917033397649408)]
def b1 : R3 := ![(-4722337772024253/1208925819614629174706176),(459468278790119/37778931862957161709568),(1477918251671431/151115727451828646838272)]
def mx : R3 := ![(-6313366779178204137410800228038884341791058536593985896448/12867700231543406267178760400816093986040402572715),(-2415922506577783601603968422935727653161667477078454304768/12867700231543406267178760400816093986040402572715),(96544950452981249432958511967595992068656698341646663680/2573540046308681253435752080163218797208080514543)]
def dest : Rect := ⟨dst,b0,b1,mx⟩
end
end Step.P39
open OpenProblems.QEDM045 Step
theorem carry32to39 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) : Carries Φ P32.src P39.dest (696121352766603367469/351843720888320000000) (696121915716556788781/351843720888320000000) := OpenProblems.QEDM045Aux.short_arc_32_40 Φ hf
namespace Step.P40
open OpenProblems.QEDM045
noncomputable section
def p0 : R3 := ![(747834232008783/140737488355328),(-226241534505889/35184372088832),(2969653386606725/562949953421312)]
def inA : R3 := ![(-2366775444955939/1208925819614629174706176),(-3427749829511657/38685626227668133590597632),(5883050630368603/9671406556917033397649408)]
def inB : R3 := ![(-4722337772024253/1208925819614629174706176),(459468278790119/37778931862957161709568),(1477918251671431/151115727451828646838272)]
def ix : R3 := ![(-6313366779178204137410800228038884341791058536593985896448/12867700231543406267178760400816093986040402572715),(-2415922506577783601603968422935727653161667477078454304768/12867700231543406267178760400816093986040402572715),(96544950452981249432958511967595992068656698341646663680/2573540046308681253435752080163218797208080514543)]
def src : Rect := ⟨p0,inA,inB,ix⟩
end
end Step.P40
namespace Step.P47
open OpenProblems.QEDM045
noncomputable section
def dst : R3 := ![(7148399175023135/1125899906842624),(-6678602298353601/1125899906842624),(3708834709446189/562949953421312)]
def b0 : R3 := ![(3072352136966027/19342813113834066795298816),(-5126050230863375/9671406556917033397649408),(1238106164227799/4835703278458516698824704)]
def b1 : R3 := ![(-6899562088241561/604462909807314587353088),(8248760967271977/1208925819614629174706176),(6474580628903019/1208925819614629174706176)]
def mx : R3 := ![(-28625168248758820201224736462791900462510037288177631232/125422037114514564486139295740323527210528701295),(-442098564331650620648753115111087365634909152792998313984/326097296497737867663962168924841170747374623367),(2023111362791589033110886664650489477144201752835000369152/1630486482488689338319810844624205853736873116835)]
def dest : Rect := ⟨dst,b0,b1,mx⟩
end
end Step.P47
open OpenProblems.QEDM045 Step
theorem carry40to47 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) : Carries Φ P40.src P47.dest (696121352766603367469/351843720888320000000) (696121915716556788781/351843720888320000000) := OpenProblems.QEDM045Aux.short_arc_40_48 Φ hf
namespace Step.P48
open OpenProblems.QEDM045
noncomputable section
def p0 : R3 := ![(7148399175023135/1125899906842624),(-6678602298353601/1125899906842624),(3708834709446189/562949953421312)]
def inA : R3 := ![(3072352136966027/19342813113834066795298816),(-5126050230863375/9671406556917033397649408),(1238106164227799/4835703278458516698824704)]
def inB : R3 := ![(-6899562088241561/604462909807314587353088),(8248760967271977/1208925819614629174706176),(6474580628903019/1208925819614629174706176)]
def ix : R3 := ![(-28625168248758820201224736462791900462510037288177631232/125422037114514564486139295740323527210528701295),(-442098564331650620648753115111087365634909152792998313984/326097296497737867663962168924841170747374623367),(2023111362791589033110886664650489477144201752835000369152/1630486482488689338319810844624205853736873116835)]
def src : Rect := ⟨p0,inA,inB,ix⟩
end
end Step.P48
namespace Step.P55
open OpenProblems.QEDM045
noncomputable section
def dst : R3 := ![(2356695696525561/281474976710656),(-4976602244046781/1125899906842624),(4915679869664785/562949953421312)]
def b0 : R3 := ![(1106436397171051/1208925819614629174706176),(-871702692911677/38685626227668133590597632),(-13030228594717/18889465931478580854784)]
def b1 : R3 := ![(-196115859333277/18889465931478580854784),(-7061521359470503/302231454903657293676544),(1947607743513473/151115727451828646838272)]
def mx : R3 := ![(6751411463008880069611923730142187084360279465454993408/9060803542956287514474652863309672418263396393),(-8684282460302652434260641825700752615586706331369734144/15101339238260479190791088105516120697105660655),(-20036896457411550164901545156708666855609252328868151296/45304017714781437572373264316548362091316981965)]
def dest : Rect := ⟨dst,b0,b1,mx⟩
end
end Step.P55
open OpenProblems.QEDM045 Step
theorem carry48to55 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) : Carries Φ P48.src P55.dest (696121352766603367469/351843720888320000000) (696121915716556788781/351843720888320000000) := OpenProblems.QEDM045Aux.short_arc_48_56 Φ hf
namespace Step.P56
open OpenProblems.QEDM045
noncomputable section
def p0 : R3 := ![(2356695696525561/281474976710656),(-4976602244046781/1125899906842624),(4915679869664785/562949953421312)]
def inA : R3 := ![(1106436397171051/1208925819614629174706176),(-871702692911677/38685626227668133590597632),(-13030228594717/18889465931478580854784)]
def inB : R3 := ![(-196115859333277/18889465931478580854784),(-7061521359470503/302231454903657293676544),(1947607743513473/151115727451828646838272)]
def ix : R3 := ![(6751411463008880069611923730142187084360279465454993408/9060803542956287514474652863309672418263396393),(-8684282460302652434260641825700752615586706331369734144/15101339238260479190791088105516120697105660655),(-20036896457411550164901545156708666855609252328868151296/45304017714781437572373264316548362091316981965)]
def src : Rect := ⟨p0,inA,inB,ix⟩
end
end Step.P56
namespace Step.P63
open OpenProblems.QEDM045
noncomputable section
def dst : R3 := ![(18998197087967/2199023255552),(-2668060247765405/562949953421312),(2645228611633295/281474976710656)]
def b0 : R3 := ![(1493327672179403/302231454903657293676544),(-5554766217996365/2417851639229258349412352),(-1940732334399847/604462909807314587353088)]
def b1 : R3 := ![(-1493327672179403/302231454903657293676544),(-1940732334399847/604462909807314587353088),(-5554766217996365/2417851639229258349412352)]
def mx : R3 := ![(813421191223222475915411921182426455403045637737116860416/8175549540509401300247234841422918970865211577339),(-666968208084747969947115401983123141086316898504176304128/8175549540509401300247234841422918970865211577339),(-272439183694790882194417119211860120574843854990098825216/2725183180169800433415744947140972990288403859113)]
def dest : Rect := ⟨dst,b0,b1,mx⟩
end
end Step.P63
open OpenProblems.QEDM045 Step
theorem carry56to63 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) : Carries Φ P56.src P63.dest (1392242705533241031813/703687441776640000000) (1392243831433147874437/703687441776640000000) := OpenProblems.QEDM045Aux.short_arc_56_64 Φ hf
namespace Step.P64
open OpenProblems.QEDM045
noncomputable section
def p0 : R3 := ![(18998197087967/2199023255552),(-2668060247765405/562949953421312),(2645228611633295/281474976710656)]
def inA : R3 := ![(1493327672179403/302231454903657293676544),(-5554766217996365/2417851639229258349412352),(-1940732334399847/604462909807314587353088)]
def inB : R3 := ![(-1493327672179403/302231454903657293676544),(-1940732334399847/604462909807314587353088),(-5554766217996365/2417851639229258349412352)]
def ix : R3 := ![(813421191223222475915411921182426455403045637737116860416/8175549540509401300247234841422918970865211577339),(-666968208084747969947115401983123141086316898504176304128/8175549540509401300247234841422918970865211577339),(-272439183694790882194417119211860120574843854990098825216/2725183180169800433415744947140972990288403859113)]
def src : Rect := ⟨p0,inA,inB,ix⟩
end
end Step.P64
namespace Step.P71
open OpenProblems.QEDM045
noncomputable section
def dst : R3 := ![(5013685515987983/562949953421312),(-1521418800683605/281474976710656),(5470216349008605/562949953421312)]
def b0 : R3 := ![(196115859333277/18889465931478580854784),(1947607743513473/151115727451828646838272),(-7061521359470503/302231454903657293676544)]
def b1 : R3 := ![(-1106436397171051/1208925819614629174706176),(-13030228594717/18889465931478580854784),(-871702692911677/38685626227668133590597632)]
def mx : R3 := ![(-2590815252721929620414172016062612423678972566614048768/724864283436502906331104860442217078664007736655),(4408977510568088587123587242917574929719089403315355648/724864283436502906331104860442217078664007736655),(-901310064024019017771000555609823704611604236297306112/21965584346560694131245601831582335717091143535)]
def dest : Rect := ⟨dst,b0,b1,mx⟩
end
end Step.P71
open OpenProblems.QEDM045 Step
theorem carry64to71 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) : Carries Φ P64.src P71.dest (1392242705533241031813/703687441776640000000) (1392243831433147874437/703687441776640000000) := OpenProblems.QEDM045Aux.short_arc_64_72 Φ hf
namespace Step.P72
open OpenProblems.QEDM045
noncomputable section
def p0 : R3 := ![(5013685515987983/562949953421312),(-1521418800683605/281474976710656),(5470216349008605/562949953421312)]
def inA : R3 := ![(196115859333277/18889465931478580854784),(1947607743513473/151115727451828646838272),(-7061521359470503/302231454903657293676544)]
def inB : R3 := ![(-1106436397171051/1208925819614629174706176),(-13030228594717/18889465931478580854784),(-871702692911677/38685626227668133590597632)]
def ix : R3 := ![(-2590815252721929620414172016062612423678972566614048768/724864283436502906331104860442217078664007736655),(4408977510568088587123587242917574929719089403315355648/724864283436502906331104860442217078664007736655),(-901310064024019017771000555609823704611604236297306112/21965584346560694131245601831582335717091143535)]
def src : Rect := ⟨p0,inA,inB,ix⟩
end
end Step.P72
namespace Step.P79
open OpenProblems.QEDM045
noncomputable section
def dst : R3 := ![(3076438660763769/281474976710656),(-2124841380792903/281474976710656),(4619216321855195/562949953421312)]
def b0 : R3 := ![(6899562088241561/604462909807314587353088),(6474580628903019/1208925819614629174706176),(8248760967271977/1208925819614629174706176)]
def b1 : R3 := ![(-3072352136966027/19342813113834066795298816),(1238106164227799/4835703278458516698824704),(-5126050230863375/9671406556917033397649408)]
def mx : R3 := ![(48950143900611525226784802047105426447782101622328393728/815243241244344746221463712110434122825421795795),(41217414994451275364563615532378702058256206292515291136/815243241244344746221463712110434122825421795795),(1048254712201152620373783193536455776065202680917655552/163048648248868949244292742422086824565084359159)]
def dest : Rect := ⟨dst,b0,b1,mx⟩
end
end Step.P79
open OpenProblems.QEDM045 Step
theorem carry72to79 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) : Carries Φ P72.src P79.dest (696121352766603367469/351843720888320000000) (696121915716556788781/351843720888320000000) := OpenProblems.QEDM045Aux.short_arc_72_80 Φ hf
namespace Step.P80
open OpenProblems.QEDM045
noncomputable section
def p0 : R3 := ![(3076438660763769/281474976710656),(-2124841380792903/281474976710656),(4619216321855195/562949953421312)]
def inA : R3 := ![(6899562088241561/604462909807314587353088),(6474580628903019/1208925819614629174706176),(8248760967271977/1208925819614629174706176)]
def inB : R3 := ![(-3072352136966027/19342813113834066795298816),(1238106164227799/4835703278458516698824704),(-5126050230863375/9671406556917033397649408)]
def ix : R3 := ![(48950143900611525226784802047105426447782101622328393728/815243241244344746221463712110434122825421795795),(41217414994451275364563615532378702058256206292515291136/815243241244344746221463712110434122825421795795),(1048254712201152620373783193536455776065202680917655552/163048648248868949244292742422086824565084359159)]
def src : Rect := ⟨p0,inA,inB,ix⟩
end
end Step.P80
namespace Step.P87
open OpenProblems.QEDM045
noncomputable section
def dst : R3 := ![(6735739981003973/562949953421312),(-2494432042212635/281474976710656),(4338652918937771/562949953421312)]
def b0 : R3 := ![(4722337772024253/1208925819614629174706176),(1477918251671431/151115727451828646838272),(459468278790119/37778931862957161709568)]
def b1 : R3 := ![(2366775444955939/1208925819614629174706176),(5883050630368603/9671406556917033397649408),(-3427749829511657/38685626227668133590597632)]
def mx : R3 := ![(-111166681378851432002286737499546207697421083981255802880/12867700231543407532708539447769725614961198376261),(462878541802968278471063081783701785644619389326417985536/12867700231543407532708539447769725614961198376261),(721505773306085511840144011843109546948501953742903443456/12867700231543407532708539447769725614961198376261)]
def dest : Rect := ⟨dst,b0,b1,mx⟩
end
end Step.P87
open OpenProblems.QEDM045 Step
theorem carry80to87 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) : Carries Φ P80.src P87.dest (696121352766603367469/351843720888320000000) (696121915716556788781/351843720888320000000) := OpenProblems.QEDM045Aux.short_arc_80_88 Φ hf
namespace Step.P88
open OpenProblems.QEDM045
noncomputable section
def p0 : R3 := ![(6735739981003973/562949953421312),(-2494432042212635/281474976710656),(4338652918937771/562949953421312)]
def inA : R3 := ![(4722337772024253/1208925819614629174706176),(1477918251671431/151115727451828646838272),(459468278790119/37778931862957161709568)]
def inB : R3 := ![(2366775444955939/1208925819614629174706176),(5883050630368603/9671406556917033397649408),(-3427749829511657/38685626227668133590597632)]
def ix : R3 := ![(-111166681378851432002286737499546207697421083981255802880/12867700231543407532708539447769725614961198376261),(462878541802968278471063081783701785644619389326417985536/12867700231543407532708539447769725614961198376261),(721505773306085511840144011843109546948501953742903443456/12867700231543407532708539447769725614961198376261)]
def src : Rect := ⟨p0,inA,inB,ix⟩
end
end Step.P88
namespace Step.P95
open OpenProblems.QEDM045
noncomputable section
def dst : R3 := ![(3316048946263335/281474976710656),(-380990737876415/35184372088832),(1349946135255877/140737488355328)]
def b0 : R3 := ![(-6979464808275491/4835703278458516698824704),(1285569888272373/302231454903657293676544),(4799340993003879/1208925819614629174706176)]
def b1 : R3 := ![(5517751410787165/9671406556917033397649408),(7588424402852635/4835703278458516698824704),(4065328938268677/2417851639229258349412352)]
def mx : R3 := ![(-1762944527458785525307039864211143526819564896028459008/5187274444243642144723869806112149990553863321),(638988933761451080820960483155403064490037860576002048/6783358888626301266177368207992811526108898189),(142146895758116293868550512539155206677307967521423360/5187274444243642144723869806112149990553863321)]
def dest : Rect := ⟨dst,b0,b1,mx⟩
end
end Step.P95
open OpenProblems.QEDM045 Step
theorem carry88to95 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) : Carries Φ P88.src P95.dest (696121352766603367469/351843720888320000000) (696121915716556788781/351843720888320000000) := OpenProblems.QEDM045Aux.short_arc_88_96 Φ hf
namespace Step.P96
open OpenProblems.QEDM045
noncomputable section
def p0 : R3 := ![(3316048946263335/281474976710656),(-380990737876415/35184372088832),(1349946135255877/140737488355328)]
def inA : R3 := ![(-6979464808275491/4835703278458516698824704),(1285569888272373/302231454903657293676544),(4799340993003879/1208925819614629174706176)]
def inB : R3 := ![(5517751410787165/9671406556917033397649408),(7588424402852635/4835703278458516698824704),(4065328938268677/2417851639229258349412352)]
def ix : R3 := ![(-1762944527458785525307039864211143526819564896028459008/5187274444243642144723869806112149990553863321),(638988933761451080820960483155403064490037860576002048/6783358888626301266177368207992811526108898189),(142146895758116293868550512539155206677307967521423360/5187274444243642144723869806112149990553863321)]
def src : Rect := ⟨p0,inA,inB,ix⟩
end
end Step.P96
namespace Step.P103
open OpenProblems.QEDM045
noncomputable section
def dst : R3 := ![(1632113951012337/140737488355328),(-7156983428108429/562949953421312),(1626693065655233/140737488355328)]
def b0 : R3 := ![(-5987520892975819/1208925819614629174706176),(-2167899342098999/9671406556917033397649408),(3720767916411205/2417851639229258349412352)]
def b1 : R3 := ![(-3733335810060549/2417851639229258349412352),(1452966273573859/302231454903657293676544),(292099241925959/75557863725914323419136)]
def mx : R3 := ![(-1247788670390174082660668649027778594370904998595520364544/6433850115771377080702839490900798227863359894777),(-477488610703026945313945369819508312845838212497032609792/6433850115771377080702839490900798227863359894777),(95406856256030349425909933180522169323681078223554215936/6433850115771377080702839490900798227863359894777)]
def dest : Rect := ⟨dst,b0,b1,mx⟩
end
end Step.P103
open OpenProblems.QEDM045 Step
theorem carry96to103 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) : Carries Φ P96.src P103.dest (696121352766603367469/351843720888320000000) (696121915716556788781/351843720888320000000) := OpenProblems.QEDM045Aux.short_arc_96_104 Φ hf
namespace Step.P104
open OpenProblems.QEDM045
noncomputable section
def p0 : R3 := ![(1632113951012337/140737488355328),(-7156983428108429/562949953421312),(1626693065655233/140737488355328)]
def inA : R3 := ![(-5987520892975819/1208925819614629174706176),(-2167899342098999/9671406556917033397649408),(3720767916411205/2417851639229258349412352)]
def inB : R3 := ![(-3733335810060549/2417851639229258349412352),(1452966273573859/302231454903657293676544),(292099241925959/75557863725914323419136)]
def ix : R3 := ![(-1247788670390174082660668649027778594370904998595520364544/6433850115771377080702839490900798227863359894777),(-477488610703026945313945369819508312845838212497032609792/6433850115771377080702839490900798227863359894777),(95406856256030349425909933180522169323681078223554215936/6433850115771377080702839490900798227863359894777)]
def src : Rect := ⟨p0,inA,inB,ix⟩
end
end Step.P104
namespace Step.P111
open OpenProblems.QEDM045
noncomputable section
def dst : R3 := ![(7111318463525767/562949953421312),(-6876420025191031/562949953421312),(905744198182549/70368744177664)]
def b0 : R3 := ![(3886252210758117/9671406556917033397649408),(-6483997651984187/4835703278458516698824704),(391523546405503/604462909807314587353088)]
def b1 : R3 := ![(-5454582764147405/1208925819614629174706176),(3260609066359035/1208925819614629174706176),(5118605420434265/2417851639229258349412352)]
def mx : R3 := ![(-14709618636638151702979541938114578421603541904374366208/163048648248870570299702541102149979662111058655),(-87377400848649877836555246144737792452067815391278137344/163048648248870570299702541102149979662111058655),(15994099666470741469983174883228484133864633318305169408/32609729649774114059940508220429995932422211731)]
def dest : Rect := ⟨dst,b0,b1,mx⟩
end
end Step.P111
open OpenProblems.QEDM045 Step
theorem carry104to111 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) : Carries Φ P104.src P111.dest (696121352766603367469/351843720888320000000) (696121915716556788781/351843720888320000000) := OpenProblems.QEDM045Aux.short_arc_104_112 Φ hf
namespace Step.P112
open OpenProblems.QEDM045
noncomputable section
def p0 : R3 := ![(7111318463525767/562949953421312),(-6876420025191031/562949953421312),(905744198182549/70368744177664)]
def inA : R3 := ![(3886252210758117/9671406556917033397649408),(-6483997651984187/4835703278458516698824704),(391523546405503/604462909807314587353088)]
def inB : R3 := ![(-5454582764147405/1208925819614629174706176),(3260609066359035/1208925819614629174706176),(5118605420434265/2417851639229258349412352)]
def ix : R3 := ![(-14709618636638151702979541938114578421603541904374366208/163048648248870570299702541102149979662111058655),(-87377400848649877836555246144737792452067815391278137344/163048648248870570299702541102149979662111058655),(15994099666470741469983174883228484133864633318305169408/32609729649774114059940508220429995932422211731)]
def src : Rect := ⟨p0,inA,inB,ix⟩
end
end Step.P112
namespace Step.P119
open OpenProblems.QEDM045
noncomputable section
def dst : R3 := ![(1031313783633167/70368744177664),(-3012709999018809/281474976710656),(4226399372839503/281474976710656)]
def b0 : R3 := ![(2799087280936993/1208925819614629174706176),(-8821011046758131/154742504910672534362390528),(-8438825122193507/4835703278458516698824704)]
def b1 : R3 := ![(-77521600096787/18889465931478580854784),(-5582622810463377/604462909807314587353088),(3079438229041571/604462909807314587353088)]
def mx : R3 := ![(3415974023052142941139282520341947593002584430074415546368/11597828534983599908386820830174065551893905091141),(-2636362792205282528795467203202654661572298078560259670016/11597828534983599908386820830174065551893905091141),(-2027591361483969258402179089131210239075413289911367761920/11597828534983599908386820830174065551893905091141)]
def dest : Rect := ⟨dst,b0,b1,mx⟩
end
end Step.P119
open OpenProblems.QEDM045 Step
theorem carry112to119 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) : Carries Φ P112.src P119.dest (696121352766603367469/351843720888320000000) (696121915716556788781/351843720888320000000) := OpenProblems.QEDM045Aux.short_arc_112_120 Φ hf
namespace Step.P120
open OpenProblems.QEDM045
noncomputable section
def p0 : R3 := ![(1031313783633167/70368744177664),(-3012709999018809/281474976710656),(4226399372839503/281474976710656)]
def inA : R3 := ![(2799087280936993/1208925819614629174706176),(-8821011046758131/154742504910672534362390528),(-8438825122193507/4835703278458516698824704)]
def inB : R3 := ![(-77521600096787/18889465931478580854784),(-5582622810463377/604462909807314587353088),(3079438229041571/604462909807314587353088)]
def ix : R3 := ![(3415974023052142941139282520341947593002584430074415546368/11597828534983599908386820830174065551893905091141),(-2636362792205282528795467203202654661572298078560259670016/11597828534983599908386820830174065551893905091141),(-2027591361483969258402179089131210239075413289911367761920/11597828534983599908386820830174065551893905091141)]
def src : Rect := ⟨p0,inA,inB,ix⟩
end
end Step.P120
namespace Step.P127
open OpenProblems.QEDM045
noncomputable section
def dst : R3 := ![(2652839157010665/1125899906842624)+(4)*Real.pi,(3476234512995255/2251799813685248)+(-4)*Real.pi,(7013353389009475/2251799813685248)+(4)*Real.pi]
def b0 : R3 := ![(3518400145354931/281474976710656000000000),(-6543738066638963/1125899906842624000000000),(-4572521526693703/562949953421312000000000)]
def b1 : R3 := ![(-3518400145354931/1801439850948198400000000),(-4572521526693703/3602879701896396800000000),(-6543738066638963/7205759403792793600000000)]
def mx : R3 := ![(18592358998672194186536725601781620750306770944000000000/472743923897766407709217346316139545827191290989),(-45734654441806367479821699642177228381632856064000000000/1418231771693299223127652038948418637481573872967),(-56044254156292002605652968852698406222318010368000000000/1418231771693299223127652038948418637481573872967)]
def dest : Rect := ⟨dst,b0,b1,mx⟩
end
end Step.P127
open OpenProblems.QEDM045 Step
theorem carry120to127 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) : Carries Φ P120.src P127.dest (696121352766603367469/351843720888320000000) (696121915716556788781/351843720888320000000) := OpenProblems.QEDM045Aux.short_arc_120_128 Φ hf
open OpenProblems.QEDM045 Step
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem carry0to63 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    Carries Φ P0.src P63.dest (11137941644265688176379/703687441776640000000) (11137950651464942917371/703687441776640000000) := by
  have c0 := carry0to7 Φ hf
  have eq1 : P7.dest = P8.src := rfl
  have e1 := carry8to15 Φ hf
  rw [← eq1] at e1
  have c1 := Carries.compose hf c0 e1
  have eq2 : P15.dest = P16.src := rfl
  have e2 := carry16to23 Φ hf
  rw [← eq2] at e2
  have c2 := Carries.compose hf c1 e2
  have eq3 : P23.dest = P24.src := rfl
  have e3 := carry24to31 Φ hf
  rw [← eq3] at e3
  have c3 := Carries.compose hf c2 e3
  have eq4 : P31.dest = P32.src := rfl
  have e4 := carry32to39 Φ hf
  rw [← eq4] at e4
  have c4 := Carries.compose hf c3 e4
  have eq5 : P39.dest = P40.src := rfl
  have e5 := carry40to47 Φ hf
  rw [← eq5] at e5
  have c5 := Carries.compose hf c4 e5
  have eq6 : P47.dest = P48.src := rfl
  have e6 := carry48to55 Φ hf
  rw [← eq6] at e6
  have c6 := Carries.compose hf c5 e6
  have eq7 : P55.dest = P56.src := rfl
  have e7 := carry56to63 Φ hf
  rw [← eq7] at e7
  have c7 := Carries.compose hf c6 e7
  norm_num  at c7 ⊢
  exact c7

theorem carry64to127 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    Carries Φ P64.src P127.dest (11137941644265688176379/703687441776640000000) (11137950651464942917371/703687441776640000000) := by
  have c0 := carry64to71 Φ hf
  have eq1 : P71.dest = P72.src := rfl
  have e1 := carry72to79 Φ hf
  rw [← eq1] at e1
  have c1 := Carries.compose hf c0 e1
  have eq2 : P79.dest = P80.src := rfl
  have e2 := carry80to87 Φ hf
  rw [← eq2] at e2
  have c2 := Carries.compose hf c1 e2
  have eq3 : P87.dest = P88.src := rfl
  have e3 := carry88to95 Φ hf
  rw [← eq3] at e3
  have c3 := Carries.compose hf c2 e3
  have eq4 : P95.dest = P96.src := rfl
  have e4 := carry96to103 Φ hf
  rw [← eq4] at e4
  have c4 := Carries.compose hf c3 e4
  have eq5 : P103.dest = P104.src := rfl
  have e5 := carry104to111 Φ hf
  rw [← eq5] at e5
  have c5 := Carries.compose hf c4 e5
  have eq6 : P111.dest = P112.src := rfl
  have e6 := carry112to119 Φ hf
  rw [← eq6] at e6
  have c6 := Carries.compose hf c5 e6
  have eq7 : P119.dest = P120.src := rfl
  have e7 := carry120to127 Φ hf
  rw [← eq7] at e7
  have c7 := Carries.compose hf c6 e7
  norm_num  at c7 ⊢
  exact c7

theorem carry0to127 (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    Carries Φ P0.src P127.dest (11137941644265688176379/351843720888320000000) (11137950651464942917371/351843720888320000000) := by
  have c0 := carry0to63 Φ hf
  have eq1 : P63.dest = P64.src := rfl
  have e1 := carry64to127 Φ hf
  rw [← eq1] at e1
  have c1 := Carries.compose hf c0 e1
  norm_num  at c1 ⊢
  exact c1
open OpenProblems.QEDM045 Step
set_option maxHeartbeats 5000000
theorem solution (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let rect := fun p x y : R3 => {z : R3 | ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧ z = p + s • x + t • y}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(2652839157010665/1125899906842624),(3476234512995255/2251799813685248),(7013353389009475/2251799813685248)]
    let inA : R3 := ![(3518400145354931/1801439850948198400000000),(-6543738066638963/7205759403792793600000000),(-4572521526693703/3602879701896396800000000)]
    let inB : R3 := ![(-3518400145354931/281474976710656000000000),(-4572521526693703/562949953421312000000000),(-6543738066638963/1125899906842624000000000)]
    let ix : R3 := ![(118991097591502042793835043851402372801963334041600000000/472743923897766407709217346316139545827191290989),(-292701788427560751870858877709934261642450278809600000000/1418231771693299223127652038948418637481573872967),(-358683226600268816676179000657269799822835266355200000000/1418231771693299223127652038948418637481573872967)]
    let dst : R3 := ![(2652839157010665/1125899906842624)+(4)*Real.pi,(3476234512995255/2251799813685248)+(-4)*Real.pi,(7013353389009475/2251799813685248)+(4)*Real.pi]
    let b0 : R3 := ![(3518400145354931/281474976710656000000000),(-6543738066638963/1125899906842624000000000),(-4572521526693703/562949953421312000000000)]
    let b1 : R3 := ![(-3518400145354931/1801439850948198400000000),(-4572521526693703/3602879701896396800000000),(-6543738066638963/7205759403792793600000000)]
    let mx : R3 := ![(18592358998672194186536725601781620750306770944000000000/472743923897766407709217346316139545827191290989),(-45734654441806367479821699642177228381632856064000000000/1418231771693299223127652038948418637481573872967),(-56044254156292002605652968852698406222318010368000000000/1418231771693299223127652038948418637481573872967)]
    ∀ (γ : ℝ → R3) (a b : ℝ),
      a ≤ b ∧ ContinuousOn γ (Set.Icc a b) ∧ Set.MapsTo γ (Set.Icc a b) (rect p0 inA inB) ∧
        dot ix (γ a - p0) = -1 ∧ dot ix (γ b - p0) = 1 →
      ∃ (δ : ℝ → R3) (l w : ℝ), Set.Icc l w ⊆ Set.Icc a b ∧
        (l ≤ w ∧ ContinuousOn δ (Set.Icc l w) ∧ Set.MapsTo δ (Set.Icc l w) (rect dst b0 b1) ∧
          dot mx (δ l - dst) = -1 ∧ dot mx (δ w - dst) = 1) ∧
        ∀ t ∈ Set.Icc l w, ∃ s ∈ Set.Icc (31.655934 : ℝ) 31.655960, Φ s (γ t) = δ t := by
  change Carries Φ P0.src P127.dest 31.655934 31.655960
  intro γ a b h
  obtain ⟨δ,l,w,sub,ac,go⟩ := carry0to127 Φ hf γ a b h
  refine ⟨δ,l,w,sub,ac,?_⟩
  intro t ht
  obtain ⟨s,hs,e⟩ := go t ht
  refine ⟨s,?_,e⟩
  norm_num [Set.mem_Icc] at hs ⊢
  constructor <;> linarith
