-- Prove2me | solution 1 for OpenProblems.QEDM045Aux.first_crossing
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T18:00:48.589876+00:00
-- url     : https://prove2.me/submissions/36958f79-143c-40b5-9664-0a55280528aa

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
def dx : P → P
 | [] => []
 | _::l => plus l (0::dx l)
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
    rw [dx,ep,ev]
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
    (h : ∀ x ∈ I, ‖g x‖ ≤ b + ‖f x‖ / 2)
    (t : ℝ) (ht : t ∈ I) : ‖f t‖ ≤ 2*b := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  obtain ⟨m,hm,mx⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) cf.norm.continuousOn
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (fun x _ => (df x).hasDerivWithinAt)
    (C := b+‖f m‖/2) (fun x hx => (h x hx).trans (by
      have hx' : ‖f x‖ ≤ ‖f m‖ := mx hx
      linarith))
    (convex_Icc (0:ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) hm
  rw [z,sub_zero,Real.norm_eq_abs,sub_zero,abs_of_nonneg hm.1] at H
  have hm' := H.trans (mul_le_of_le_one_right ((norm_nonneg _).trans (h m hm)) hm.2)
  exact (show ‖f t‖ ≤ ‖f m‖ from mx ht).trans (by linarith)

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
    (hh : h ∈ Set.Icc (0:ℝ) (1/4)) :
    ‖Φ h (curve x 0) - curve x 1‖ ≤ 10*e := by
  let F := fun t => Φ (h*t) (curve x 0)
  have dv (t : ℝ) : HasDerivAt (curve x) (slope x t) t :=
    hasDerivAt_pi.mpr fun i => vd (x i) t
  have approx (t : ℝ) (ht : t ∈ I) : ‖slope x t - h • abc (curve x t)‖ ≤ 5*e := by
    rw [pi_norm_le_iff_of_nonneg (by linarith [epos] : 0 ≤ 5*e)]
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
    constructor <;> linarith
  have bound (t : ℝ) (ht : t ∈ I) :
      ‖h • abc (F t) - slope x t‖ ≤ 5*e + ‖F t - curve x t‖/2 := by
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
  linarith
end
end Step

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
    (lg : ∀ a b, |g a-g b| ≤ |a-b|) (x y : ℝ) (sm : |y-x| ≤ r) :
    |f y - f x - g x*(y-x)| ≤ e := by
  let z := fun t : ℝ => x + t*(y-x)
  have dz (t : ℝ) : HasDerivAt z (y-x) t := by
    simpa [z] using (((hasDerivAt_id' t).mul_const (y-x)).const_add x)
  have h := mvt epos.le (f := fun t => f (z t) - t*(g x*(y-x)))
    (g := fun t => g (z t)*(y-x) - 1*(g x*(y-x)))
    (fun t => ((df _).comp t (dz t)).sub ((hasDerivAt_id' _).mul_const _))
    (by
      intro t ht
      rw [one_mul,← sub_mul,abs_mul]
      have le : |z t - x| ≤ r := by
        rw [show z t-x=t*(y-x) by unfold z;ring,abs_mul,abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans sm
      exact (mul_le_mul ((lg _ _).trans le) sm (abs_nonneg _) rpos.le).trans (by norm_num [r,e]))
    1 (Set.right_mem_Icc.mpr zero_le_one)
  simp [z] at h
  rw [sub_right_comm]; exact h
lemma scalarMix (f g : ℝ → ℝ) (df : ∀ a, HasDerivAt f (g a) a)
    (lg : ∀ a b, |g a-g b| ≤ |a-b|) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (p a b : ℝ) (ha : |a-p| ≤ r) (hb : |b-p| ≤ r) (hm : |mix1 u v p a b-p| ≤ r) :
    |f (mix1 u v p a b) - mix1 u v (f p) (f a) (f b)| ≤ 3*e := by
  let err := fun x => f x - f p - g p*(x-p)
  have H (x t : ℝ) (ht : |t| ≤ 1) (hx : |x-p| ≤ r) : |t*err x| ≤ e := by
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
    (ha : ‖a-p‖ ≤ r/2) (hb : ‖b-p‖ ≤ r/2) :
    ‖abc (mix u v p a b) - mix u v (abc p) (abc a) (abc b)‖ ≤ 6*e := by
  have hq (z : R3) (hz : ‖z-p‖ ≤ r) (i : Fin 3) : |z i - p i| ≤ r :=
    (show |z i - p i| ≤ ‖z-p‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (z-p) i).trans hz
  have hk (f g : ℝ → ℝ) (df : ∀ a, HasDerivAt f (g a) a)
      (lg : ∀ a b, |g a-g b| ≤ |a-b|) (i : Fin 3) :
      |f (mix u v p a b i) - mix1 u v (f (p i)) (f (a i)) (f (b i))| ≤ 3*e :=
    scalarMix f g df lg hu hv _ _ _ (hq a (by linarith [rpos]) i)
      (hq b (by linarith [rpos]) i) (hq (mix u v p a b) ((mixNear hu hv p a b).trans (by linarith)) i)
  rw [pi_norm_le_iff_of_nonneg (by linarith [epos] : 0 ≤ 6*e)]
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
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (1/4)) : ‖Φ t a - Φ t p‖ ≤ 2 * ‖a-p‖ := by
  have H := bound Φ hf t ht.1 a p
  rw [dist_eq_norm,dist_eq_norm] at H
  have E := Real.exp_bound_div_one_sub_of_interval (show 0 ≤ 2*t by linarith [ht.1])
    (show 2*t < 1 by linarith [ht.2])
  have G : Real.exp (2*t) ≤ 2 := E.trans (by
    rw [div_le_iff₀ (by linarith [ht.2] : 0 < 1-2*t)]
    linarith [ht.2])
  exact H.trans ((mul_le_mul_of_nonneg_left G (norm_nonneg _)).trans (le_of_eq (mul_comm _ _)))

lemma flowMix {Φ : ℝ → R3 → R3} (hf : IsABCFlow Φ) {u v : ℝ}
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (p a b : R3) (ha : ‖a-p‖ ≤ r/4)
    (hb : ‖b-p‖ ≤ r/4) (h : ℝ) (hh : h ∈ Set.Icc (0:ℝ) (1/4)) :
    ‖Φ h (mix u v p a b) - mix u v (Φ h p) (Φ h a) (Φ h b)‖ ≤ 3*e := by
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
      ‖h • (abc (F t X) - Z t)‖ ≤ 3*e/2 + ‖F t X - Y t‖/2 := by
    have time : h*t ∈ Set.Icc (0:ℝ) (1/4) :=
      ⟨mul_nonneg hh.1 ht.1,(mul_le_of_le_one_right hh.1 ht.2).trans hh.2⟩
    have mixb : ‖abc (Y t) - Z t‖ ≤ 6*e := fieldMix hu hv _ _ _
      ((nearFlow hf _ _ _ time).trans (by linarith)) ((nearFlow hf _ _ _ time).trans (by linarith))
    have tri := dist_triangle (abc (F t X)) (abc (Y t)) (Z t)
    simp only [dist_eq_norm] at tri
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hh.1]
    linarith [lip (F t X) (Y t),mul_le_mul_of_nonneg_right hh.2 (norm_nonneg (abc (F t X)-Z t))]
  have zero : F 0 X - Y 0 = 0 := by
    simp only [F,Y,mul_zero,(hf _).1]
    exact sub_self _
  have H := stability df zero lim 1 (Set.right_mem_Icc.mpr zero_le_one)
  simp only [F,Y,X,mul_one] at H
  linarith

lemma mixError {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (p a b x y z : R3)
    (hp : ‖p-x‖ ≤ 10*e) (ha : ‖a-y‖ ≤ 10*e) (hb : ‖b-z‖ ≤ 10*e) :
    ‖mix u v p a b - mix u v x y z‖ ≤ 50*e := by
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
    (ok : rowTest m p a b d s t δ) (x : R3) (er : ‖x - mix u v p a b‖ ≤ 53*e) :
    |dot m (x-d) - (u*s+v*t)| ≤ size m * (53*e) + δ := by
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

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
namespace Step
noncomputable section
def T : ℤ := 2473120852079020715041934863620554096996784210205078125000000000000000000000000000000000000000000000
def h : ℝ := (T:ℝ)/D
theorem hlim : h ∈ Set.Icc (0:ℝ) (1/4) := by norm_num [h,T,D,Set.mem_Icc]
def x0 : Triple := ![[23561944901923448369984726014081388711929321289062500000000000000000000000000000000000000000000000000,133720627439650552873938359485565619729326513707071783026452593228904562471735452227840270323082529,-40066979661810993208493885821832778850809444004968272356554785374946190882618308211,2209016324672159094835833191922244768381230945165186545024706110954248102556054590635767488705125,-355126971790075280130503828647139794292045511465036034132274502973285840608591077,12080475204464393458890469198302360008409966263221359981510437059882835156270768034573633155865,-1277563936915139049322656620397552515152568323910895058708540425027683970433739,32110755072585091295433439537765988096632729979818099508092638965386803145426058463135928062,-1889216173133475220117639739661296976739232751613160919873028774139099671647,38821794485649608159932737513138519743734197529974030401392349574739667562584614607745552,8034197283838643305522278546880460956297403000189077322513946710211970290,-130029054678718796125111336720263946138145006265985273142815508017567401286637171367909,89456714715273131426044846007749081457235390227944937088713181824392421,-1187034924242528839416917410254641610534645491535209684938844893000181429010811383565,520273585346430647927029594495228284824254117859227867840434572940716,-6169097439772816377020774079848142473194147328910448454514877255523609505994419396,2042983544742491884508203346495135804453618464908280764023560669432,-20947516527172981437772930883953199767889627995032553247046028816351495893389246,4538798713693213930492663427733126179419417299746462294922055890,-43815235992628753928534438882154712564403665833791826820013707055934609824275,-7654438026051971849847035847460869708983553426598127651806671],[15437582381295800182385846710531041026115417480468750000000000000000000000000000000000000000000000000,-723456384264589698289972490580790856085689931748101133314801028093083060208280461323017454780639640,-14110793774291724079546895991573500553008578083767361533825171576943168527337011234970333244317636,2135884293989360670070825638623657839810692757982448462812078225869514808272800843389340921803627,-154871118032446414886102902739230433540488878477296639815821159171503477208347195940264525284580,-8587292637555969155094850773250226029929266384320780682579884975254108919938251330308993440446,-662301353730111105241149180921247612360078326931357100368799564656864043817574286666215381646,31981329747151565694334761107475030581979180107088851827760390708195112410367003568461403533,-1306159835002564436012526973209372848994222360046498319050166076678893085988178884709219432,-158024088361543936701410174238082231070308484394541761209294569587754664728615513673870282,-389862141826508661162283457054363369061302942016924659628452706978821130023202931943367,656129080938964350949888561270466802685083837460219801249108536356609788687048426634999,11947049367352285648594453730209443004067835453324243052571047527774480147759445220717,-3135642430077055862203834519960961932866459270077956655721672587970162611695235449358,78514969779312139697391435212996827449774408958146698123012876887748948899147537850,15346354009145710847502299543249316668582718996161068032711905799336779208639271892,350501819778755369857525886169779052205207318040093771297373151010135408259620805,-70806548484826564218222042224816857013002340121196925843246573232908808108452310,1021699600451581886735271400160136821523648533795944870372965893727449910089307,366483702089913531252527077291166052016479137676459672052307416767534898395593,1297590908423754151608527558024709668528298334910364105223928830658535604364],[31145545649244765762375664053251966834068298339843750000000000000000000000000000000000000000000000000,723456384264590023626082898946112655689649691872652318421462141152117172680509611669786367737976708,-14110793774291719663950061021912993776546225061623360031275423657351222895654155536557084289953647,-2135884293989354011093623624077494811763225641995368660983004834332148395276061862569271128465425,-154871118032446471681181524853158102502449965980528604705000212224117510740852015949007404363700,8587292637556013033627487407966628609762956315559285763144581889995961800944609782298224795816,-662301353730111126269775221180662987320862720613132980051310167109364547850577493765329539087,-31981329747151447614506403849461267596553492327133215725317019079228331935485352200369133160,-1306159835002566703974552483705361886115453227979131898115209557638781723461782670561667159,158024088361543973653870806138902609281065392396817956460705379962392683816539168489291447,-389862141826505539279054210504991614838824790700684441801970448643980621769581768684967,-656129080938965940437800015880472441373613657663138047181741249968041163643552359911171,11947049367352252478824253914562605877507519077771396141900432266278537023341911308341,3135642430077043439118340385297786131306916142624789361109065367755850110599825975095,78514969779312390290489328129478501262942756784809424022941430653664675436871727881,-15346354009145773093256606589118433645753712809167650697620573504070048492257322864,350501819778754775161023420547558007440692835166136676937544353929923563752135476,70806548484826356671987368586432601344884240104412432855623183156790861689725574,1021699600451589532816722717744550591190322572674014800696771898459212419794157,-366483702089913807084236870915229868218349455146471683842960876456463997982585,1297590908423728443533671856750204914776553100507533327971518210636685994182]]
def s0 : Triple := ![[7071067811865475893475485797668419415160422656580495484380542605128218191073972064874307707387895806,-94554762447096817533041243715268925841852563583150658001249305636480751593146252362225361360388016,-632196108091616502347164947487409317793607334531751146812608589103863638867859029099624294969303,-1559192500919503306491209662148261906053150348277768071113471423165826765631318721163170966131384,-20877881024638721606345932116712905133256055293012540064964128148188950559810141389720657852134,-8402557978638085619818920644938553030244378631196622243688458709523048429301263521518815541592,-286129545075752264778115371281508953376500680566138967213288895038857735279081360669254775557,-19637071098540526250723218198966296766614503800760719726170325956446318984183105391545196216,-2171781876959278947215084806149280905241503300593246130672060183185138802065099544473104875,12435315019945872899360791339954290917731593612924646657435306697500004822484952509673140,-10195124498789668502769127312368322801286750058205300705368712658082552178955402611709115,436966482965687182482449738181859627696853887273072739064594876878367682622297237276513,-27862538121411810860910610575937718991737623035693168376200370327103615464801489708089,2940709905661215581758510561032061694853919470601770949532849562765187625779043962036,2711898725211479093208920659290305627898489626475520285413579282529095661176860079,13352952078908250515411988356505637107229790225250205456083254325633214500705310684,552689724038583595162732884515430997273789458868710524795512491850454114960413978,37468459813264676113725389528342587547028162658759628206737159763966489232112209,3941087635384136419862696784867476793480753451886590594952607624810592097600905,8837856870202925116335621964097207759508222808571902631607965657493698283755,17832259827744218592871611301848985427402323968283210601045770744584305299900],[9996344931487101053810168484901107781022625103237868856596126742574661838270376026542365872887149234,-19558494593532848855454271758701165567276418026295376660423881773627314930278852273468940846513384,-26541374289099245803065047050639549889265719819561722880716863699489871732048852944015042505726368,-945676889547275109835719689244478352117616932099121813016480949917076697420340887801080562571032,152734593884080559097723683262799291151067482006601659311746205209585377707054327495747561101929,-7665432063336988951778819622481663333116783245619608824623049243599210373340458952835459169887,-1191339284591172769446940760382312636336514931956514988200583562949937004675952566259555539247,-22614316136484126080233215402366606992772373876688582106525515463926066024778372465062698791,3578914835084996671176356194340992432724000590374698343587804127675574050153262875965871808,-28199289574555281161366533518116801022977538436530738429323441342201656456615778902541263,-39378574568612627781471760042834261167448881900208758892617703230194637945791390530055911,142724526827501886739638293155031101301892472277089345577668628291184280932137883742055,136963016427344272644835004629988730175688129099487998318956158471650576044984921334064,1503915499467395118157675092737706913758099193723131260797445173229463727040576318921,-928076865372883909916935805067723436544470027274650347080235812471961679934190676629,9322968152590666655992217913272941255831254277829731105857640925151970966033162870,5419865233193965108368020865092705718611887130545061264336340074405491111977147302,36893425060531193699921526686750544921647814895701284801892943177250471546404557,-24214391842518367124987926475414912456379222167726116047190749872601831802787916,96097646571358563880350304086190442867055920237984065717654627802153260948934,167489099939703594757072575728359244612179443774072279842490181089334836349317],[270347943828217915748017161399050107021509232889790896215760608241290849407243043472590966908501887,-723191955999531900065261612006356804816100354757757704380410693379371643375060490473500667755742720,13398150293475284947971938638976976205938854346326396004733051849583820917066376605856210105262313,2793553561782831620055083970725491242787747349381132769442601619101335348996128985847674520823858,122117720150119072716863977362226450097982563961163916888967174362222718623730828952671522914944,-13419354796632528276495838996434235068845708846421138219313453876041786462111815287443233271812,454436517566739099889533528720491696887485001396341852132480185077610826757240062318732727635,87112919316790938322846609738782031936521789562726985988050372361048412098907356014801068965,706387134452257346043450993893428731171055602057161105466825789510080394252505058475905705,-306559896723175216007978178434846395771311609244060225309588846344639488976049566452570302,-2891730099367229248183102938933981028677206692337997421382215926843239808467659197323836,2744408277289978079557764904495260860907299421846189228259374073054260067234393441432304,-31198341969783838069908045622268053086807448396878227032828741116586484683297963421203,-10798158335558365086823044650692662208103757465134764790669914712050870528157792655483,-187084390798779708897511852707448200177261208788501962098886852832936778595057773982,68740350215776307045204139005397128008878182554574116430057525613138414027125463037,-719956286532819041850646945369511243943095308756990976849740849822270483215269532,-389695269594121753809501248222038929747438794920596364016903193901230348662910665,-1683074814480087110917931992496050470629355412131200158447899698455326489441602,1886122053315593826813793736746190095333095767226179259942010484577863613019501,2881070458127687289146245462249033177905184619921942193838669914754378783366]]
def c0 : Triple := ![[-7071067811865474594541401444428501717956219599939679362940677962757115726695176672905412051271379879,-94554762447096834902469319961590886702188337916703341825128464867077843315142462139687295787806402,632196108091673049480664976382185925586787943919110674468682426377193798841945044636226612284135,-1559192500919504350614974267031974237513309541306745296780825257093290925500036058627653846165076,20877881024639214930483555621400626823552082514952784064664550167372206857373783880556390532566,-8402557978638106373559916494798750010443001957109508383942744660692649065299552125564676205420,286129545075753806760512259664761597002945394020585746167357256238548203280250133810505959235,-19637071098540732093231756538805707014872770573815639477276548999433955460093907910358444418,2171781876959277282757104971859546394838440941031068390353658235274191422294266729855247631,12435315019944686908572119238922095564896623830293327013302752515829922062898772678358387,10195124498789611968635945129245033069617877038410817560232570823344398042084755366783643,436966482965683383513249334079662070263799565487252869619847966764674632268349614496468,27862538121411363300026674222123127337404376435208153920592030489262180504736753972954,2940709905661216511478001773079825512485256442770185657244690855618724232542727018002,-2711898725213779931202873314225308147976685337745179474890744047759810612832075801,13352952078908354563225102197975743437497734182378670980525732500251747254355331761,-552689724038590866563762445528882773367862958266134633830301030668188689290389062,37468459813265497976032461166488688982507419691752709877884468579586822021049157,-3941087635384137424883794339300415990437085441148937069753535750539562596312210,8837856870207020473671568084420782736029082344352938817958129850338353393872,-17832259827744049374706866511733086962621713245045156925299562924023580088145],[270347943828217303648425985471760531820011093353717290629248959834866907952177970367394703420890257,723191955999531576045676170972840808754319327881913963390580571494557190569715597832643074035851438,13398150293475291623453751769088003505832922867166212960073588769835963436570252976894052029485141,-2793553561782837363841870476350355183751923918276527218667484466901269037720270002900730278294621,122117720150119038660887994219751840284124358288746250437776009017981202376327437199090642389927,13419354796632497281716044685309605302626197171958420577503921676856762155693065136741428602218,454436517566740334928542897206540735997641201307065367066913646091355940478526278943651747738,-87112919316790999434819250956440502303500480039215480464894374101396734501747274104719568900,706387134452263742630085594252958545146170258923115305990875037414420221471560896239732385,306559896723175540868660869485808072337975069084104522890205725277308830228538836153807497,-2891730099367148821523005290665673296723231768816633809107068228173691757252777998975946,-2744408277289973738966905056866926005989722949501266333631768855846109210448940173711083,-31198341969783753487097280628590107621247486114089769171227359248309967870850891382545,10798158335558394538801457783644693206849010724397344589648836012490451230662126757067,-187084390798778618545237594403326752003722368499937446778924586581322631553463915811,-68740350215776174873188815124098034144029246884798884194132612703174335059872080917,-719956286532827457861886546524108213940725600896595906703548684456908461799113358,389695269594122084154768353945503296569325314538763258597864132585214731632686176,-1683074814480086201228387155656460201693802650651095353480807870187432124238955,-1886122053315594445824224999520453854848830209626006412739847902038415339395602,2881070458127310009712222901651573535666861204754537902491213845270868624639],[-9996344931487101037256131281636351277423611458390506171053817674106718732939134678145811694591028912,-19558494593532901933584826152857259236215337435294503736390469370645596869508039159779429466663444,26541374289099270032136192460313677226489976037267235654295394175423275765020867686163118655968398,-945676889547275235361776877293528419156378626623418435693103765175762162302437063591344888125855,-152734593884080165313319891406088059846753010908181809328323719328558277514003439708474918041857,-7665432063337009195347592649140032950442832301433747437301629279232428059311947064043807445801,1191339284591174569633600454746426180370292582535453382416685641823322503568168004313571840903,-22614316136484258559176892641581659390134820956542524893692899545014089893750179387727154738,-3578914835084993661971533893652055447403178804550608400744475623602327645614885792794820844,-28199289574556593384693604304710574261702007340701777595482950793689285596226717738101188,39378574568612613618020506339875366673348732187850802936487587945078528677749032509788895,142724526827499697223700406244804890566223697292079391318409033071566594883944558019720,-136963016427344478105461472776207105076456656363792404490682533872304005827169597145796,1503915499467381862143510985890194401357463770913394792853127975348477722037758831548,928076865372882435418541239596740910292957066399134497022512016754316187957905660849,9322968152590809178043383854306828059127052726245027714322683803456396061451613453,-5419865233193972103499847900273484715228646336060387545415014584336012543942312622,36893425060531459061053138101138170685245520601812130680620753949741689643924546,24214391842518346938960144743604103566348034409278100661819186789983552022197771,96097646571364738236359856461376969098146307480072980370626528211728378679177,-167489099939703587953908074667248100854269372615516064341736679828770007993186]]
def l0 : Triple := ![[0,23561944901923448369984726014081388711929321289062500000000000000000000000000000000000000000000000000,0,-21801288290835808511326746192436680203560141296329022426658912334081618348995624250500885750805060400,0,6051658805568308809318095370221579548074854141587438716189289087774068180883738514232302692849311573,0,-799921585464216256426829951680925656789686000148728211618549102152189921601498249273643158314103888,0,61678981253312544257692808978121120989075980027470927787329253763746732449437634567420835489265096,0,-3112911536074780314631332451528949747336979412279967066903438759506564131815971267242276739661383,0,110780788689827470451410391797082783434211213826129078504826136598291249038559250624842321973081,0,-2928649713239119712481303728768223297378289874060274767379740325069069259294184604319443387651,0,59775167024656506313497288625105048727427847780251700918460996470491202595986933239823779012,0,-970324426878949524006260912302993759026614054636866352053425354806650843779811402480278475,0,12825961920547753152271144392584636934838448892113321236433311351627505827902762985735847,0,-140721903652814174276224068507021415032337153828473985570881991809680000584907395175008,0,1302065174645144397319628471290222193789676059302607808141536165735658233974278236876,0,-10297170014569631811544255661006398902940712528649867817368110865047922997068854523,0,70401858870924895854144314055749496766467053598301373227492349992554565926642116,0,-420265219450011412356422725014407268503371224576641485426523209516983526671466,0,2209437922323482296377831121387889550320603630594348102980033383245944452677,0,-10307589505193177980630718953000449557313466703491306277056911432159321967,0,42961077172752139266530004979917881595888930987553248568752286153129477,-160391409807952065337876510896822688706532508885104922677510452115188],[0,15437582381295800182385846710531041026115417480468750000000000000000000000000000000000000000000000000,0,-6131780700402925887143689043531476826878417387487070513066417295733743073873437706289580620911897500,0,730659768398486100638173652786070278585635601078847620134345633847005181420195557799192123954688089,0,-41459540154930896621695573086471117489987344302225558704520719074194824622757414411653925103862249,0,1372304731674391724913942344259064666295413739165464409979878553957588676394678843180341819761480,0,-29731474766345235228894520325344721930728041262786672681151067065221128994287083707103844365894,0,454203451391345644024726208171787352306539532461011097314543075469395715521776091575066183058,0,-5154537596272206523992414069774781934778634186534708045063864721576084533314591496341398238,0,45162646564025052187110291091087759007938860806651864603581838900804749872444525994827644,0,-314710950245377605405780626872778818292848163942309004372257193916283398241364224520436,0,1785751979679099960204065646510402100403965238237396395071979681864340829980191385381,0,-8410643011134766228068651260450333598676963829311124053887264424980628729200213327,0,33406926823036678276802395045654357135054824321102233634677785301410948247317434,0,-113411733843587532413067095560924870348090740279828869566886624757025387022577,0,332859178599170597305816448735133323800640162963654673328529216774300146836,0,-852974729765085580832169944605533933709772123896096377263147990167217034,0,1925000395699741811920587366130666607749183058819345086306018486991485,0,-3855160274183939709857144461174594845355289023524854375156010340569,0,6897580688996798614885554117693306266099755907458315927083481856,-11075833924028029811673047332412498213201274243938931066796205],[0,31145545649244765762375664053251966834068298339843750000000000000000000000000000000000000000000000000,0,-50354302097989119396496527954979643284776617981522375243746023056671339203372180780278751771600998463,0,24422969836494435998705761332829381009432812671973860683955179622470700753571620471149474762731141578,0,-5640804788527429953475989314039793789546138675653480875981300211263668639129586793684678233739243003,0,759977022065169066102010456713310983606145591175485166190385394862245539136696973492996195202060046,0,-67019265531697649403935101382241998715781537400543396473642016723221944246699013137713107889547692,0,4167416945951089919693619875619590403459867870596997918718799720295190575554328180879950955969755,0,-192503906133353678792344515217373592760399154954460963279779379796845377539716715213128183991042,0,6865347583808894176667201129326678837618396796635696022928757233685192102438240396060560192597,0,-194727958818815145143653208175049787517693075820384045935883847781364958272778120094073232104,0,4497497273750911280907996829651746143003156855470707418964357551455390051374275346449247477,0,-86220845947283501507154622004783912894698197099849623403203891357250929419739891239129176,0,1393968361597470213461605164057204665141624119208350719500846228690428517402196687090607,0,-19262280036289344282823718864928483129764243484145780196705886299775853937903523543924,0,230114269746472016105886887614150784277577379854784423701675733274809078245511588234,0,-2400227956659201422775942966806920537152689533777728268194522800534967043477229010,0,22048571603358648864637611610795488558639183575420870728170523798378151991527405,0,-179731991134554402118227501649829792051482222907063008942569377421808757615967,0,1308919833472051954439521772838775920267490145247010286591282156901413815398,-8517146254204531722211521546210035427997122194229021385591903862109600829]]
def j0 : Triple := ![[10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,-27758262378063818951342475500138075467264220171990737121286031002798111444462847430258989334106445312,0,12842018837490553687935176223271490022533527681708540581139670854651746465566356312910559748352712462,0,-2376480855700672643610194120627749984974793274342600492390311051053096611156756469104438441230543859,0,235596354032088902816124783298686839324831311055387764144414885169424492106190239921076052503824217,0,-14532767578973194462325718527305898662432336616168032271930900226034284493797791394296936685058985,0,611218750812965505607648373865207245226971581731122948668862251267567228014188500084298318465026,0,-18644363137866708405097005701605456634932619797581619267528999681768386884399834148059903825974,0,431279269877337785669839630088299345093810539590330751657570554537481954458370032833044629084,0,-7824551066323488837579253015018309679722797108443448182814043474213014375411152213000419259,0,114313653415561282958767128991681779166628602948706974791005578000573419564353483660553994,0,-1373657309482338241555353435382519943414130197171000569752324691424655983211234178604378,0,13815340584839115085156424863608040418152526677258185998785600925123764102012153759220,0,-117996876552700863384514901243491826568684599239905373398885294448826054004797600969,0,866504830460814060131687469734845401015085422719264572040003587430377548987360394,0,-5529349065699076496142539929173000811913770412757133560651736177850205229766942,0,30944581077737298917580028220099104246760674657505500290139863140360743823596,0,-153113689970606204746045494634190725403024204635472003869664408013273245437,0,674630155536127887965971538786081066644106435726113554433375839373700323,0,-2654357313407538329953545989583625612086590622922521007965786004697080],[10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,-11915947488964725426444008259621055618762115186313200634776504789613671420056562055833637714385986328,0,2366496742662745753143685218936551877593524175720042320523458636028520405636987448980009570131240300,0,-187993672789168981783992252391930338693777461666430675598412762601521423582181607162544460845595604,0,8000438332904836993738523700405434274767015475855491675774479736940076114870805377243810903397079,0,-211850673474654503113419205785151582228717429850375151787606823825107403687202023243371148003842,0,3824850758523932256594730573961323653377340364664691177426860721922828081855012007767993792348,0,-50084308562305577955993231014145287015966107756105965102759696747164280171472328727834379902,0,497334992374616374224191048802377698555702340953241429294802673628297728148078902381748591,0,-3873344871608235850983363826425941475899835232844479238468779510458564392021657931995844,0,24291881103544502521928275931101882873851387347133571056803138543202438743194206000204,0,-125307696812991678822132043573383582331280310894240023922409238793759855503092190217,0,540999976516928015315259788220203800210360122720292405802720379852637701271359504,0,-1983546865140573478961288380099880355301712251532654729758510347136872645889703,0,6252867800771341113453068945221655086028412717896878643758647516273366835856,0,-17128469969983826933066519548927158046131997827862136059230962066361090005,0,41149586437225098475771527126693219222444846182827190904215072091650735,0,-87403977037181699500279664736237624092371033135665415246097370920067,0,165317650905037427584131070941159038374485371961098580517731886502,0,-279788221042278194631938825886838242992727730454661635040969350],[10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,-48502250689459477882591348659646316994982898230794673404217835950558157520617896807380020618438720703,0,39207805365719539960270068719835503985268478682612197455718083412580529037949706477066480427289358623,0,-12677778698877757156061776706469134012859890729667118846957072298556442602945100038110455039758892145,0,2196074287994494212363907303084851088877121422166763895231886686764810015088613060486246437876801462,0,-236698990331078197563766331388504135507242198451457043151122909839706968856223562527162062583499824,0,17394596616636211813316511496496929674658372901476910786672544896691252458069247243272774726921059,0,-927117676639684841435959728647106442701067423113530447769316362778736575821479609861646025425018,0,37472744975839352810212955468046797734197769591091556881091683864282148300215763888968679217229,0,-1187916647608067605038463836668638804081992268566670765139227081949691194650883761716924189434,0,30324542652878309802301779305354490971566888191178857819604548482118357113489724951859207144,0,-636713666577104045926641772183084164358613351177024177099177087617214826594543104471017480,0,11189147055698411895110858792879725179373842246457056494826720617898692341865424650124891,0,-166984250922065164711692915710964397696256380765611358504052441792332292597635992771142,0,2142622222067092484254068563309804019177590645501674114616715937945985820048083714546,0,-23890114976437893096649925683116585836208331515400419076221709119016203934381077181,0,233613779352258265858252974203718609312652331248460788823358166423222254544497845,0,-2019749392273672515795068386741002050570148198420313339036702473949268715253120,0,15549585929196999084112506246265478460516622343459279448537857163992111273068,0,-106618274056418823038512513772893157569076219079832834615914941947121298732]]
theorem ok0 : certify T x0 s0 c0 l0 j0 := by decide +kernel
def x1 : Triple := ![[23561944921454492626072435568218566004361491650342941284179687500000000000000000000000000000000000000,133720632822299042747087040714977255719315964314622752219273972515231216216573106591837127663302140,842278117112100012301264006808477881163047725504241795849865015530759722803032458839595276,2209016413506458912329667020526707115305390724212970345906113852479124975767472980032352933843683,7445001726424561198728241014816646490088170913869788914017192509807720942470479685608808,12080475686293500763586980086625172900563967883057107241483123877222577530983069298259929484984,26691678619155167696483316850072070833374087133013479489348089405747293154111069497052,32110756254295099364335497066894922333686823547401271928580797307114119838868925330226669582,39262399558709086071035542478832751643328755352572683428823724031491479250770755723,38821794454275681949838269310526523348573712799811071367331817202494610180978787780739424,-167650067247305002439123683567130762453691311061936323597137848941460655578587347,-130029074913725247652865679843088743831929638046400264207408670251453081939744992732615,-1872754533848292756832133848681239385628495754137482405653729112034087664816927,-1187035070701049333384397578953086266485534882292941848263342478723428196909145430475,-10857648238317316245966187640506522678499228225980873057525165125897464606450,-6169098146088459979631238170992806900534541626091248864461788480842227151116306629,-42724174307037120967104927193489221966688853687276448340483809875095194227,-20947518715382882036275019143177438613379038052773299258650224445813923469340299,-94411866534716817424602353411297970508348454550200891712970511114991439,-43815238053161092804491241631185775344312361347646327489309760443876995146639,158962130815398572989429274762668493774082174095625930841568376614132],[15437582372214539346512492123952853262380813248455524444580078125000000000000000000000000000000000000,-723456387595247212850880920596705135155465970943199852800509597988212513642971070521731316538958677,-14110794369649543697691705563514294369582631427035340880649226166667848097401842124967563081539071,2135884222678368123284313234738326014333109047344933779163664603003225474167287011395336267634273,-154871124371941265615642825500673130576525668259209818034077831644214930244105671266628936658371,-8587293116344557941014598729002427932332079190909138872936593325991277792950355965912542261556,-662301382749015630105165724403217952280936978862798983634321389559784906099445548718997953717,31981328316543421314374145966571733575456369934153693150845698442396774703012980747524075655,-1306159885084793752612478618969472259080185141390479886602529129165908855161547740004003970,-158024089326213265425532419716673248525912654899935209324097248696581363007854768546262445,-389862077225536337603769549129462960241840588524492706039641890614635046729361871722003,656129095885235557637193839460916790649347045567735240521572159341326444327995715535157,11947051044531216332780657250490538642367300718484210120836276040626618076228087971816,-3135642291869464981538387408224652995543512814327927652783715479838724182412526949515,78514979246847890543882194740621399628795660362595774261794008099206955599620518773,15346354698615804626987630349151879910558539959735678051016745875261473370863051972,350501866842141251210057746724606438609504134332600705797232914342782454434300798,-70806545905264082598267581182212798325331970179252092210347053151421557356913787,1021699699207556739051157773770999869526302796440078856972988305788321476446161,366483705603694630812662084127023573472323473571472944053925602314348402478189,1297590997574053449343756857886463965289009557187372881343907502410498643821],[31145545636553469063551860540606242011563153937458992004394531250000000000000000000000000000000000000,723456380788360510000347859623817935293886470628426448077950124434361740091095544091484303156488928,-14110794314449141077147300148490385343591753530593747648203147426199877199839356047566284036497803,-2135884360976586002194100536213888593042370487688567857922153806454482071753904057903175878516383,-154871124114770804151496884663595411782229713808920703769194942939633089145689884417315844732601,8587292202394160525588203704829830050925481574908176772652481544603228659541458843033202775383,-662301376780182475739360070705608174627872870585406349288549534496150011537567981666347397010,-31981330782029254424851111371093505758225303380701644366580237051273096876074556793441552160,-1306159867653906779949383440069025746108151145740408147548895393777088738726931016623160459,158024088570051083112587501369566877433277248164714057574756572306520250252891886013711970,-389861972371031133422875387352485080959668140799836559700784281172256107649681823319334,-656129062763284146426896788142662948294612796568384427141553072535511393429266644624398,11947050810428678691673294888080951720180254314555915751300679164480435989931714539505,3135642551264998870349578644837257177427016512005929539944891342598747939394443132705,78514979110404353969457881049728568555720757388116493546228765944381899307394000432,-15346353401377642139006301919123847228899405989821955877733608702671475066802843473,350501851060941281822975280417560396587867110158117010093436356489413652006856616,70806550238201660585889194403951979258044462938114025126209678151663654055928663,1021699693561951431778818909442779514696947637226265972776286755298204486572262,-366483699882166191863739924831665318182461697714999688313143569626903734915432,1297590683395863438048429892480442798250022851656580224328558802372849898584]]
def s1 : Triple := ![[7071067798054942042854591784837078907358477435141405556379005277527096963694467892776418559759144087,-94554766437879397717064562305060563529452968423925870426049365375015125702016990092709238053333142,-632196753332975089002543742000056328635145044817418793933197846622155775698668857675492076463282,-1559192574403957457688269301608536183757003478384705702163834636051908814837711216863839306909691,-20877887874254189365765787707384521722563224097043672939410589979857835840231866866750069731052,-8402558520623314869676171034891882256074383976105573196279104706251445949069362546038469775486,-286129584091314185592864600035940953266709962349187129644701561624740543339282560120024493021,-19637073723478063589641029705652747349373562477516909440244085283361076091430688166535348456,-2171782030662729103240682179094612776657668154389051784123754801063982948554597610242165228,12435307415202756461379289886829402697154002822141702007729004026450527996602925131561370,-10195124662739769829710250391941202224756816599434152876062404907035164571346390736404907,436966498622925639381573215381520573896303107764988081124079814372876297282026268782930,-27862534829264396552245750756444954270782061493488222373645883266539967909821742835947,2940710262147289964704534617909707184219282026861311634817517425576873827477635294156,2711931095861990933020426404158350192200200063568859424025340862504518293769008022,13352954610588131176161749494384087328771615352073226372809569228904056766352737889,552689902444349098272896203747297726008176716786441215875065508482074990190899093,37468471252113203143684246899938575331522232452272575862699308560642316233813673,3941088270603776218538022067839554645002935140046820227042254394061788014056627,8837887053597161538329398272980497587410660590725714802268549750897750437614,17832260599479744681991258895493152975095530557482384948757409046542532010342],[9996344931241591030253602782734631026183237106700368036107939731008424306266533885990808353289532720,-19558495340325971620414298624507985132359944707095642020257207914981225223969982101786646967850224,-26541374558232305144022630243846672098180025686070286387478380949633051314793490884792320190613911,-945676936456518132160395990147483140403034021491586050547311596449356659019618843320818246916772,152734588577409332118063729599405331725871876232350662687661876744425151146278218348059348054539,-7665432516834954218054530112210088733332160195329911293495366268825699759574201024384644857536,-1191339320726529019548807065398868360638485724093345314004685444213794875817063221274950010338,-22614318886313614367630870636475963029462544722111982117290690559195741341993736413525226618,3578914653349182069622500596626185838509274423318558060150139696197694858998254794451436800,-28199299954720364680650670208984425505633446566695710695674838662779425570572575945490917,-39378575109371574894462197281802498178700343421241054364951938884637971279490006209362760,142724501824057533072760909925573131824698503408884321335554700128115707661052851867559,136963016711032377270158859497296070351860291606406569187365804282768414819860890365263,1503915691699531456577408453583491393985947729405076712809743907878124914593377364624,-928076844262105321059530690769302806978493895470317267810557425532616379967496963083,9322969826159732053233385261705034385563213581565808818732702858889873862472259768,5419865380140126354770124728739805533943117817671518287029051043061533010615783754,36893437602676825326494880851606885572674124631191588807059436219432256688777656,-24214391056736066526668652509673683339608949017538669216219860858465340005812714,96097683841691757494000672321328906936741300110323689067025265397860490189923,167489102005695170196617194176362771629849537053348932975890077602624083518944],[270347956514875858458924346278423032703663990071293208666640738744386891952884618376916248101938108,-723191952499750705893378851732379224533517841144674310182572884936517046455683910119500448552396659,13398150806549811421330029402569755278145854799037464206279071167468805770349600905957503269184968,2793553621775841732339013545604260921901896009619924901541784892626685020089671907304841954640686,122117725450164197300814143592224634284292049848079713244239748766272628397472191909948185668181,-13419354413623020397794754475592841369795338887369740248175631684370160942481362692914051711014,454436541053788428477912512566892615848724640849554609928024823338113910352264256676072365010,87112920868329373516323390082401652334804828908840722660222835021691986850381422476401118052,706387241388952053880483928334916565774423364936627524106090174385347017826672853574492992,-306559891604891109143668167663878920567817224482639130720570863091852165126669944149970069,-2891729992319229670484342005469237552183270728348053360983402507020412246573129702857134,2744408269445270180566193008080171607612267222378028443326492936197292026255687769049482,-31198343124963163751758103369792877150777106906805460332680486111553858516116828128543,-10798158529527868448271636156171410792392826453696397683860856172828548605822138120576,-187084412283109734659545950770867778210804269949459657782902198380419089289981446179,68740348603087506366425305384445424201363368817556244270320678546917347314297665388,-719956377580483154888330203157214003113905802902240597235423013781148298095541147,-389695276076993845340323006721303895223851909476210094555101281737044855267573452,-1683075322093078393419424950956162205853104095748810173531801112465675383878085,1886122031157490339592047247488882001155012921947175416874853724175966426236119,2881070423784674671541242295588917649772162097913248752141740038885663062255]]
def c1 : Triple := ![[-7071067825676008418188883236887287351330019925095051879571985494474602508477692389627121817974223378,-94554766068528750223421851871911303592478404460261583974915880637835346572644554618736292543290917,632195564641328694805429263231354100871682835301285244997819207660763624546596960686200465640143,-1559192552385143855478241805823204022416897904443399008489984328488505703977477160401011368728796,20877877533482140429810714792755447474167539955517185567516031034873097404244350404101807346655,-8402558084354333897562610723971823621621293634872240911215831511977410752088502361124911798606,286129551919599124096407373901661405021086063694096091460663822152672018788940243332133322127,-19637069404910015443753595239662145294894688284013953777810783023834141579955121539676724854,2171782066282929670527202542075729402048261896684481897027177105189877644701209963246772896,12435332251997912626973010589428884450109458824293319061666470603131861986912379951744136,10195125847970434486733872198680105127168005107785137522420291294917958591760053786629096,436966577989632800637824068489899924127492885282578334291975689517038151433837678359871,27862544207987854849268618674716796451409603750224301568410785863529826524862875678837,2940710241649475798639789345836939259680650927021605662748737392674413614292077395554,-2711882973572335210462850017203283401683862796548314067995419679748648138281037418,13352952429158641486898596420273962406573824810815530079155020372409074553647951192,-552689750459383765200502192046581734015045694944412146479298122716811687393739189,37468454047927852794623373367572761710133770895940145285745817171917808260743734,-3941088251554004187118326921709124824510239400328852752601815057256688029598205,8837801401987151300569657325493981983256608067315065625049610479428264881514,-17832264143443430897021816668611495825518552153399175136730641850053042688460],[270347952906158876356441238267246558768697651522343940821838217860728837267314375005030176625034452,723191959311210132989646709983005892270196210439072905755052136710945355174544842112948407298311160,13398150857998324640351612791780961055404708678464266822719795729970919202278799263921208734209685,-2793553501361156454570309739078428189076030528018070071163496740564360297779115474325555724456143,122117724591391385474433316162451203785405441644686466432410019769496371482540293669046472536104,13419355061185680266605402218135240827407279134654849830157714086380328188075056999378769875679,454436527527187312590263393964360354643889082341419566507195648412092845285462348694614541564,-87112919598277421928004295545920997394566550192208762035282493298183856364556165077108668721,706387026373832125116840334040867253800603324553543468847841810334985427704245740345607665,306559884826004136985775518031245890643702149442159899132744438921308583337015990779920968,-2891731106432107860341134950000094604093199035816300475688775311539640250394568440789304,-2744408360314482606184680607442427360431020396872628644990369775266027806034247352544032,-31198348513220388367866054374338161660582979441852540684131073526281233855399535575528,10798157914891203164979105147423880495157176196619172937409150090671611824194790762853,-187084412153983284881767772340074196805551593579705593818385024492890744686483085458,-68740351367152951603114825169983625384072464085956243593389080121506954174047981778,-719956345900652660289089225890588540652892885936560321927439347967165825151324560,389695269205459054809175302078069494021487599759859633600385057104818003025783782,-1683074465169566897529577469240935343326596844353949534959896971129256603372758,-1886122018302305306335981892635943557320360576975545273081343121263701889039012,2881072937919276719036474400766754048344912492184390283811070921025649820357],[-9996344931143994432501537768306663188646737355039365806633374739414000508139415712357082367894128302,-19558495417378115758570518375227302327716747160247565730464470899409449907319352878411960446795127,26541374069308184043681139161893633366237258405557499833415152136372886011479442947922379230869257,-945676918597152884412407153495788463386057318233597844486552880787938377428124755317847878998160,-152734596714310880230895648699655008643842861340967689886831889169752617251401282225966544622072,-7665432225374905231972938234938345675342124966334027351305165597573594641022340749587035170612,1191339283114348088800800283998527885882916207256455149051206905333626536578979688944481244213,-22614315131596280043831952421008204774885417728550109040148810642202743246659698360316981619,-3578914716487082126181927046158766530410430904175787886026177027579132416495321421818524917,-28199279357689921834072779357010124167772372918218103753985052120247099645173290355920887,39378575397346173203180187507662048408170849334409318417792565762516242931615254311079973,142724592549815139970267953080086750681538054900916323771495529466069107532049495229484,-136963012454587389513420461229275423691767682408671344850500179747696531541966011526507,1503915678925599891866855795251229878851054939385981775602777295366861073734995544089,928076874820048460923717457327642145004531902282483754963595623249034419432689789507,9322968665704204465056872528089759759489302804927876662106170411400208210062558013,-5419865234283040160649304825288086734779938818384902589276046855537281689695877133,36893420809392929491777032571282092630876093633928367789910042557645018584123821,24214391477248478642633556007247985783969883653636014567863158445999309198727527,96097623597508945743730101790177114828344670375350702519227024180745338818676,-167489102126870971349906186217817173531978337368647902733923834892844475978031]]
def l1 : Triple := ![[0,23561944921454492626072435568218566004361491650342941284179687500000000000000000000000000000000000000,0,-21801288345050593654072534418086399136771023679071618017280331587403956305290693457503782514186121223,0,6051658830650112676153881134356490807173899855975698518183500147985857876111873727924799136008541329,0,-799921590105731544612712672692142775648896463726653567105504651921758394418196085979480286308488519,0,61678981713456827500753655775154687021446210193301203159407603565900085314685482692363101376012447,0,-3112911564458793107108384658257846859416774304167369099991063894940185475172609312180395817343668,0,110780789883601523616560381822787337699949646122984195968677958685592366439396941883071011609369,0,-2928649749653508080998938712454608854569274139082139295720238328610534058645472569363732396735,0,59775167866989962570083582606146378941876714820476170938680206655987326354461248795788409003,0,-970324442161114954054176492841807223154480636185443556722826347572911864776105968767057776,0,12825962143814257396419069054077938481862407229125152181007942194645595721184417934693388,0,-140721906335710369159081695418892380646214753400679996025570193084421538336239293437680,0,1302065201627947503261447599510648486527667763418473577230375512976800840000564041818,0,-10297170245029856098076054383111763961821611797668400445724203324155080709557529474,0,70401860563299334678417530172749413201233812675335507593014564184176926287194734,0,-420265230249407677587073163871883859130793879584754670024867501096265597780649,0,2209437982761481349491391415955562686676838393912668527413695237647574819324,0,-10307589804240207697590639181176501796063098671196982097472080870181257319,0,42961078490375301353027613432634473756930270361641727872205973038231580,-160391414992189162935257487961476799878824203871973806807896382995862],[0,15437582372214539346512492123952853262380813248455524444580078125000000000000000000000000000000000000,0,-6131780689581743168123441669330996976904523423032961714388061463851417077725393859563215723258903495,0,730659766249408684430086171286543878988797654793768934418915828117235848806620485731650204950846922,0,-41459539984208939113753502738100072099513375818992716565707403809026172449415467954469194868168626,0,1372304724408985011766777508623339790143402789886401087745336700835512867016985047651413794824222,0,-29731474573958113386882155013195227777151074007771816506179534246611845749304932086020637141195,0,454203447917898916640007562539776125452169560713586573154145602243344301941962843787764940343,0,-5154537550789339727415397058616961570873754440991820723386475402099992043411063871308456286,0,45162646112382175456468067345028987641126440178784619539482632637511363625978735817031391,0,-314710946727892115391761517344499812653167673187809035349080119906256665877572255541681,0,1785751957619009240442951821153200869210281506047412738384426359554162648497957037922,0,-8410642897339579014285841974400115965746090933518684890261103800682818324210065570,0,33406926331740491849743228131109125627419219321057336206289911972481584549165340,0,-113411732042276899936250461233160019553145453741032033693004990184150153588657,0,332859172920778296966913423994355858037364041051865568727353390617444117902,0,-852974714210275366400785646169020123758096242331378826289793847081774742,0,1925000358330729391165957388144460769993061647744718139954595095900560,0,-3855160194810109146891082225359750809625199284781115048015209172383,0,6897580538867529340297395372115766653756304400756406997517364120,-11075833669945051242307327380482285225266857157641362618883367],[0,31145545636553469063551860540606242011563153937458992004394531250000000000000000000000000000000000000,0,-50354302036433474015513277310712603210414017578664621033143977671182366550304021299095373923510381545,0,24422969786734646958650088967354167685970828765172281686365814707542388569569142072667460612517403838,0,-5640804772437684878196305964018833417690960965216512956362797195471017711543201977694105027222003024,0,759977019278066034485168805166686987036475764970511635200186222460340523040186056577678865173722400,0,-67019265231295938555604829159018352602391466369244670374277452063034901795209655756410794326038787,0,4167416923875091311858568516695027089120267717387086969502188531756045086611141236386137692042802,0,-192503904956721131252710481286030759147070634138605796437499040931745352026720426172372274191175,0,6865347536251121870925645846247908785507748112802096288242789748374742536058244767436094136097,0,-194727957311194887846016163594261881003399568558488282174952807105304266516227458671983160512,0,4497497235265134631349584189166687285950876915601356285032166974775331184961799062493305546,0,-86220845139211299656591771594147062799579166341114792217095618105569715942759838248943762,0,1393968347396991773835203694016080776251589672909800004554570658970700108669045972996013,0,-19262279824364678157172118876525818596059820334164543074425927408984276014839546087770,0,230114267027206598244007563152372055720602623427957850757515395842189528186008097321,0,-2400227926339547874598598385338137651912787936835620758218550281268968292385922789,0,22048571306872472128342553975422725217802072526918978088543006682431513467577953,0,-179731988571230540413511295982011069745195136679759422162327750098521695277566,0,1308919813737611242056298199215005589176778584608507532844714960477107645285,-8517146118892117812832417459150208553437293934058946810569402807232982217]]
def j1 : Triple := ![[10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,-27758262424082757834312265718826429965398659369982992835711554340095394806800474009084861437557378849,0,12842018880070746385682840260492435616638816995841353501847342067116156729813589586757015773479328467,0,-2376480867520194263533637862525545763427585647091983444227755791246347361439679542657849447622653244,0,235596355594419296058952282408033053939301610148161925637800497255104733895508203662557430261778701,0,-14532767699438686164565784485195916289763501497879133669396434982801714254190655974116865939387771,0,611218756892806830962369529676490853845524223280804059212807233871871014789182528039436438888467,0,-18644363354233158233411808573201833024702438402458036917076267575967974634455235033287923921151,0,431279275597296537215573778055530573984953054614232963642270720437310260379684025294019567156,0,-7824551183070632917521943948812773328777983190558538993980346190217838328874141890580151823,0,114313655310706230296170142136159340120163140861440665251084513078824787362032130228319929,0,-1373657334532781449298139795647524478911839386887894475853850995276311108953207709203394,0,13815340859683690509547067953750032296581662632795607379477675984451062145000668968589,0,-117996879095770144765119682195702104489349210070504775768066523989797294649694209382,0,866504850572262611890009041314424152571433785495843903235227870526300328825860903,0,-5529349203201260280722061486622569928065256594942853346507725493986907564398993,0,30944581898559169501012919218228959794338140605273821859129279934780692216796,0,-153113694285869247964748135859713367640948398362607418443613174455127635926,0,674630175667926859952326274577118599288585238568541345859790033847005877,0,-2654357397001748394315283400031193037517811189733864509549876717217730],[10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,-11915947474945454202584466165612441006566705351768305982523527241529241336732381862582559953200878056,0,2366496737094315765183866523412011548984948688380476097763995656258812532599770828632445644881713126,0,-187993672125637788849262125530508802718879772669081643402242763766887615020323469730404362388834235,0,8000438295254347243027788755654767318884555605177105155508352525022561580384389200575908452366827,0,-211850672228428784948537262862408907659007749369662255542720332393924682513571868553464051686521,0,3824850731524004605113824342526230540238165283336187284854950671428393366028809410947797982990,0,-50084308149831578069283607160078174183075944945700338255184557259769132853679677692711577156,0,497334987693646354869922908623600882287584338501181368735801039106617888194329807412792602,0,-3873344830594858707430599470447122580270684404729464750261053484189389116632877335619625,0,24291880817747281410704885850499591472598058156423887128981299528805903550097548587929,0,-125307695191303737274491855814116680606031175319511780593290661322708567338945656293,0,540999968879003768832439237071181896359218293982997932631921248803022667128831311,0,-1983546834802872081547724238910912195076195615519604159545722704770004285188571,0,6252867697779188243135242835745176672946084991333495680703462926644440040428,0,-17128469667705727264052387105516883134035854077151815406939988307544529005,0,41149585662616504798103005577502285473629619184191857105545628455496659,0,-87403975289038646217289600468402150473951837602275064799914577591567,0,165317647404065862228714617258876609883391676630220467793639951827,0,-279788214788463579042315726037967058287658130931291048091168218],[10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,-48502250649931741822512182072231382839856893590145232617057486756562117328486884586008671960133398215,0,39207805301813401200552533237839997150730808323003032056408147091459301854963984250776801571861848151,0,-12677778667881841541500072651329108429383254231878579521717071225436630189671699497869256580336423959,0,2196074280835581503439126250194548243643142480487180560848085149929656990430038193224342864860805415,0,-236698989366568812200601402597483881365198805905587696340909847358228284259311818763013835190910401,0,17394596531580073663937843829032015632088733651899308963511821017266261736949740865791969217191067,0,-927117671350692362567467684202235048619799845206183295421332284122748418097467085563074375625912,0,37472744731526934714770705954466008870623299073933314367942584234664164836024731728131886143302,0,-1187916638895051322549774364580518791053007981431968834019535191555343996366763810687542747107,0,30324542405743280666391959368990775421369091217701842486432132042628415246323721634379723408,0,-636713660869196840015962665954206893063081185751385474114608927405996183794345729749151024,0,11189146946272978653829580896656642108815969288851410171008994469126268195393544780289196,0,-166984249152938567142137211719997675727742235241394650242923833823713772669071371014443,0,2142622197620761515096148658295646968903258392587125539138790774876641271599746160998,0,-23890114684393047623635086123105758528568253674143264573827860308395193731607858726,0,233613776306057770820686327672470466868912535409667854043703325264939040761390327,0,-2019749364291176303586182920507926465162943255205984153506506950687657168642122,0,15549585701093798134807752912072314261455539212569624305132262120402793838483,0,-106618272406039202332483147462199980551742408363590372321239980800705746740]]
theorem ok1 : certify T x1 s1 c1 l1 j1 := by decide +kernel
def x2 : Triple := ![[23561944776924765131023384867603454040363430976867675781250000000000000000000000000000000000000000000,133720661888600885248378969942202377823374715227403622193818058223357441206763561290528343556456748,-5390580242217952807888193191346743652241117840385757943584109722118328026434894800196753148,2209016893211677332577861740483168001035739713737546681746218236796484420793060677373482382627083,-47648013548884521465060199873600349462112134600052480058899816399991756803733510312767707,12080478288170659282282658394374805500633468786342043591198967053081887060502588389142150781585,-170826749191696708272610590109125799642194324404543910702000292761198234220131879555018,32110762635528662505582447318189011456574971867042521885583709989433025306865104005068795435,-251279310831099319786882962034181098728817911449405667465659768509625053533424641472,38821794284849720754296690148339661710009155365620250023526506136224927284691472713371276,1072961173987709976778480540366687021385405087623440245484451634869993645976560965,-130029184182823084943286248095301262230001140537474450201319226289864967745521038653165,11985634961225967404994703505587806260897221114262159257408458626414377617225676,-1187035861577464785338472592842432058676451606580437977376587566186653233892526785085,69488980702130933948038698529932898175609030173176414634677713871565168319614,-6169101960194685156776458200433789234636579319085065256298934263362531679754939931,273434823557942877427437020339276178280255576951182098456175638487658905626,-20947530531719982619722014790026888507800689936153004737246763631751026276147449,604235997406091462852503299711106168450266803649412428057005078492944636,-43815249180019689950454389384146498595065636962138162643141941216390730075736,-1017359955153766960861127446584179506714042521817377777557688428834700],[15437582300071501309913504229598402162082493305206298828125000000000000000000000000000000000000000000,-723456362016720891126776414725291191988487663168168079429631638129972265804771684590996973816472297,-14110797231299201381023334232778697371273263643909425901515617586127536330436668455022951712527970,2135884722707642057250151570416025349540801643791047165791118738876123370511423358655702255407955,-154871156959321704399356150356802127367489188254122772967904784732852947880375801003127466971149,-8587289852520167230379096645412002914842694511949002879874020728390191263634924100270932199867,-662301501250561820349246665206967734597772290527815573332245028063963239774405828761927742314,31981336370368906845404053752406069281231855252974726904008611070801561124629591980286012799,-1306160043971078028839343803979787643279593262284851929584520855878097655981406558439739194,-158024089695995629392423761629689911821077992529740947836236501097978847839435418756363069,-389861057310890999980614280382972209951497377173310414149059727244741131819003671359358,656128964614549640315490451633298248986906183760654014875645895737569455314740729711107,11947058603045620191889890717264063466619052024074048649108000007767599159342858499883,-3135643205680289315322799186985869108125547071593537669088499601314071509863623773802,78515029498322778396174695711279155564085441622076966624944061586941367937646160436,15346350119428313666790083710173813785989957845258203300162874064952585941631631520,350502019984820053707039535785619599721928553544683148576095996947530441006604941,-70806559706431169830335154830610225717099811327465064763703374144210638559344743,1021700196357897476065923153847659912796042524861598913392650027312227704974148,366483687960342471192908414636982714323789284378217099943779198210571657352948,1297589468243566221379055499193982646552628490065747347134482297804477929269],[31145545591124696412786194699151565146166831254959106445312500000000000000000000000000000000000000000,723456405580798163279680567965694572549195144550873938215224874941753053019740817812362404679865067,-14110797584581777324910055068699227293373996246569688897241044859366644656404027321297079712946671,-2135883837599000059277938090594652822363439049054684505691741979071904058368175307557818348720151,-154871158605213724335753532585668528282190919287041072107232683588913982527664366168945922138827,8587295701802998507522564234987846256177725511762801626042731456059493754472890485390692469021,-662301539451100691596079599556587585190071434084381859166554042735143980860393269462484984260,-31981320591259452674352657041656953071231135402073387341313506485861579270877056990212980255,-1306160155528802280816047829402642324920145933524967259350237584794770791710532564426747887,158024094535423032042227117072284494757809583184119324638451209391088481134344606374937159,-389861728379746177384430128880668199109960873614903251143423270474039353636596670185105,-656129176595155270844454647563030497025572690249489554235575593278031615478778522704693,11947060101302194344890961975759436560025348836453008229903153920845290132330658060561,3135641545548076575238495890593152336237644731702942095340052937378207960458005436620,78515030371569375867437795946418305763640715357213378566565649301161831891142441924,-15346358421756234628798245358782114461092495490033881163180484746411097782428891552,350502120984533122271646316484292584932529833095497475441819401439747068811233404,70806531975621279737238536828517221466086793390718915853463635054907253727092247,1021700232489977034875483197586788098683176521097326276555368613802494562935550,-366483724578106595621350568601595513561432364805784483340366284016624910169578,1297591478984057410423144713198005962469997782110598387480895041216464972981]]
def s2 : Triple := ![[7071067900252891898718743780785165131103838220396144096075052531770522703216637956351011648894784976,-94554785624260810455277400707084323344703715225211489438813306581633611558435968903276533515338896,-632192630009494285822676242609677374701199039168333064641980858091397968896578982815923496198483,-1559192830299579343492285507370611574139038634725463739195176389731256159920130341494922447619067,-20877858681236173203850591374263161702940486781740400841838198956902702323300777237996681108146,-8402558655221577979998383068761540582256865219002699628143306799475147524374542603226858191274,-286129588876404276768967958341813481394759008681107274495826874121260542286466658591772357804,-19637060259299671533508022766885904058639500088825145720924153249191900703805559816740961772,-2171783088631045717790674065991588460839089741472023957634358772498046167130151844842134841,12435425305119134492039410454077745855275814189611181921080842019482868745960038161764622,-10195133133549405009861736852361263371376357184361622623352092221843203617299877184563353,436967091119131048432687193441617417551481364770765439030109820690286794109346788194364,-27862577075511007679881959257321886454161286162190137398644276993866464012038400453602,2940712055986472949346999657142965570246735728958343116120804901838697094643908964492,2711797914706944597555294988507741136002793665572485372111007549761562338653335383,13352954320507549815584388649277940096692867485137269617366276069185989319691564885,552689893132028415677440198648418366384425150813818623303336638993180142319816268,37468422915064734833670000409528917880570573053734757214477876394479709190724457,3941091578874786191385134015032752816003813152946105753435423413257866218473522,8837501873315348636997936545883613119791263478559661688181560858201700987422,17832287448240599627259177886600849963977457640764233949480845987247320605756],[9996344929291218505155252953582508922129499361552137262347312320576072663345631733974426988365616790,-19558499866142066539306180578640879042054722918601034037995630756382383123081561799570976091112622,-26541372882436344848302015335587431920287046336848676711675356676486235422199926642966771412425843,-945677075466481701049932277022517620126358436865940499810725136814902358878622787675822920671927,152734611997555458578469166888874399332174834388716672386708815852375331819818175630449202210141,-7665433100379302393778582841835759423994470998129774328031544479403987028188953076365865351839,-1191339275139508624826990757463018466979685269165813095859225460822484484270042532511401514758,-22614309705198540707783969586008245458725271709057931045558249460790041539597081461202190729,3578914076058138876042144842046000060883511086734968812027691883958726966982695371968849918,-28199224186590660923203254466506225804357978516461836877811045607492911505672981871721656,-39378579872508725027994039536093418750283948944671330262973566047401237676769348325490474,142724947450408084327401236441557285708969368093762767232969897473626453996989640845656,136962991001693924533057769532091499399781812672488644968030290105510281403804061643467,1503916648000195895435892341932533757205786126815187382469971825126780334056138240805,-928076925834746419198522553002284610462480385431949042166447219546265391604946483400,9322971436515132984128994516100121494835944571561216932505423579435821754947405520,5419865240164190252529139787341396436638133785324451081282107435226691747635644787,36893397853224214049609363834656366772248017614099402301715631701160521314864337,-24214389504789354111252483329654057256141794556727364484299775157605212033981650,96097499538532100630626549835314942402690887160203599895757791085223239255132,167489113937585769844139566561208882906938060844029064589352808355863146618775],[270348001927043977226668337971980457613688366908801656590581849722205438989747629581906645577560771,-723191977194274697821480391069384840679540603762211572840187373458615322853038145718259329522348498,13398153906422699491651058925906621234624091433213687157762807454541637644191764502322132589435151,2793553175084075379554808638516231397598883539083469632194383120380782319933765623016649885039000,122117748574261535632888475199820612016505320583935641650838964507258991403707926038313139451627,-13419356489772783924401026461969417762537324306341587787291192801723037465308562162993800249044,454436581313581774827650063680376857124581332429128223278203337653688396806832823290291210864,87112921118306373707525232808296412414900857440416530982825289373427458751538982644420329781,706386442750036290145468345326026279311885936053916922986783459021940057151658023250994130,-306559820581252900156083851019258489115955598055589502212356936607291048398256256136460048,-2891736544585196974199994643555419768482701417139824652459474828101433832058280559735660,2744408808647013470261544881780061651502667072571833075058427896097467955775990325340348,-31198383847791257234248897183977658704678049098582363502661351660312476979001256362770,-10798155643287512414859452954132529215451463991747742602834054812473106010415902909297,-187084527472133087535776640678278583859492361735988207342706650867346892483255664526,68740357584589091382863031885007665061173210936303231478836884696490721519349881075,-719956666486848629803459229989573280450091056299316945238220055753857144371046844,-389695267106694356937353217076579175615764679639222967290839436929924442414884121,-1683072578890742866197322808351081886070688235117737031905641969336804854284174,1886121829230344405472524053176454309845731583494230201714107759735405622008031,2881086328813250666787432608223448513432793242650613364146055583629161801367]]
def c2 : Triple := ![[-7071067723478057484467058764714805192659420615862399822571968459133242034788339805018938342249503771,-94554787988105596767433149792322258846032680490623245871661041590387271016611704925841088581549835,632200237636437419515710565268830332280922080382887886170529067329341581001687929226833201415584,-1559192971220024644922136219095189001035005627291082386105417595957390076271149722492616964730114,20877924862180233211018694587106522534039212255843565698287924492356733086299086497365402860877,-8402561447343809471890076722614250791033144731563124131223939497297164341812080846892418892739,286129794775371778835295725294499365005744992160438453189934957419002420191464167118253355732,-19637087898142457209266760821127804845798774901796673481399528955529429416796102798378039055,2171782860661413193737337606678033139997443987704533007974197131760377719157474525750972616,12435266349592512270549984813089713516482570976450999343666919221866152013607029643585225,10195125548069191991870840337059397129081497403357904101017018629183260739090678991073889,436966583172154343581547094089515330382071191637946153898544655703159334479083405602198,27862517051652643294707578444182067572725628836243083567873749996124273565841635938521,2940712187173482415691729543941353676564481633388869460905720135576154023661732892065,-2712105897490004272086428778452051958891438959770344014221577220708879834715733226,13352968281667887128421808337986912752989052218130653572464478304979672121620818613,-552690865836036734523316660821400842825570816230596771590477904017007412267753823,37468533021927265740644562854356643162953443384380515747475560517069601400111216,-3941091700791207994995074103515191158279035716904353286598843693187701277976068,8838050043951222316707809150566752610112341833742742426183011342872012479138,-17832264766846794404871639287844469656180936080723799032183910350658574621687],[270348025022828129473711188099673548195719336615434152983863603437843726068638124419744951972767999,723191933600931997351507948936332586741835586972472168739052835460025156474431690687962810529805014,13398153577152250609291363357940225313389972134466210427777776168486380521767273128455532964892712,-2793553945738101588251878166702289409049174435482035387595342530644238717774093452603886177563240,122117754070407969606689991619604694055953682688387639069281897065163130482427652289767876543078,13419352345371614492868146188666608307528147660671481216440427084433501513579861984567948404845,454436667883860421724054388964414463708334522661330156106877348049079436660673292874986325363,-87112929246637364726009862827839540460448408670238166666927330761170330900418622998340469331,706387818847122583974304383500702420515624287501461293586394840944901565194669256111826147,306559863966159589440142877356401155001231598637171509714700530946520904423681991987911867,-2891729414260523731515363988416882322715981518235136753590145082314747739103574643626181,-2744408227083765504423543487178650262007638390881848567960879295183182639976424118810094,-31198349362939759488183649738671670638164574453235541930886385404007298779736244592033,10798159576963980396654960245364377196516224820836908728569968154692132996432910683117,-187084528298553393734045057444510010521495133561853382946287634694533484193338309201,-68740339894563255203878804184695415317001433011702315646783572964483190686190844350,-719956869238179517005918837962016704271115476992500026944835447727325329753212034,389695311084520770743880785928888587485060059190009345208291314668648367618333091,-1683078063204019375494025684145433244273643250240898114528311292692445960296697,-1886121911503716068529486347754958979821646511361946740512930725232334792707433,2881070238334162733603365078003285271469050391345843360963555970743819078837],[-9996344929915836744039246922650577773535405864520371999822172625833933244601962786010087256621257867,-19558499373008993100686603063734312824499866706349139168978849581571682513846031794336298153321164,26541376011550890759618017518312975988809994129117796615141547251241716298809152079085589145134782,-945677189766440283397150227115915459360166541980337306043795466902974265664317553607493053303448,-152734559921382678541941965889830153613497864101915550285785146029257797378630630147317412123053,-7665434965724207032427049298807057245843655604742527779993460589931725292387469621382909438532,1191339515857478933724382119789151114923827149869016304102717959849446113075468989300955095466,-22614333735395217296036406447801364691321114689386281201715473256524958969833520195370629575,-3578913671975614063550922002767583107984718282979342170257613091970145040639856601534635580,-28199356007622233569090952201937075729745801515614292021778677967661236590797340396771034,39378578029470068959542993451703494736679166654859381381010925126013715850640744185842642,142724366805492357523651185366088839439159223294142360481819285750861228670440984307359,-136963018242955448965677100280160786836002042856734452114944550129666742991851005539563,1503916729753905916181762604605211379768534036396166106707025755520606156432530405828,928076730263816324336904164327066031666021024103058566072535334411672569272041795550,9322978863439960784551724209823320403831178773462454167043776015042445839374922462,-5419866173649957234319459655486035766267668961382897308527600888676039623125604396,36893505330302472538863284190716339092328259779601985024217146750508054993396424,24214386813509171392802778428980086396371096117224494641016775306730010975502106,96097885101627829337488266075449534296234973948963937907044083054098769908519,-167489113162054648744180555826385421928570964793004906956635153673219200485670]]
def l2 : Triple := ![[0,23561944776924765131023384867603454040363430976867675781250000000000000000000000000000000000000000000,0,-21801287943861185726107200327943535805395511722633742401307847139581426235013912678792587976125770158,0,6051658645044766030882222349619815156886121721064190625821014349391190078925357950013191227287043237,0,-799921555758518958684291758031618289234583573893165400526471520903558926056140483065807848341404313,0,61678978308389203759121942797149919659110828993316838141772280017135601200003338820468423499353806,0,-3112911354417104014248402979405136772974732338811087135045183175607152105084938007175004819337127,0,110780781049673811384143747920004166434912103318960661218592438604009688862692190092164283374507,0,-2928649480187044160811082297937371107584593954628430456398837539715819891401427078166719811667,0,59775161633722650816642927743245961744788225750927015752999583823551135361497202722167299915,0,-970324329073096171197960498044565769973974056332616407874519530650633523683772943925613220,0,12825960491642213639251748281258896768144533803494246407316648635149286510205773972839551,0,-140721886482279685596682613066460840482947859531392429339246420664466768247230462916057,0,1302065001955217230719137319558925116063561614887722177042602431879141121331228503296,0,-10297168539624313993450414381669436936571183010144508566046516830966183602851090636,0,70401848039729417523445039880379566723684700077240088669240286719981879599961179,0,-420265150333881674288917064838584161441460535052146000031527631496977392537903,0,2209437535520326319060410329291083442387027645504120971792007049015696417039,0,-10307587591292387370888018810842583150185921992830206495188119036128146906,0,42961068739964832998777391100430982909090762545924495858201922463462464,-160391376628838506905853831459983551987345779356780876034024536842031],[0,15437582300071501309913504229598402162082493305206298828125000000000000000000000000000000000000000000,0,-6131780603616478377146474861880970671783835305807360275815596304547074519075697245065158706408537236,0,730659749176782432229702517473161811939006824376595541315783885757788526590600817253758393800168125,0,-41459538627965494247797390969071030041716261009661440139970338027498719984650633755074713454250524,0,1372304666691393666272339369467988519720586124927688578919878006403121551418604488508556307594432,0,-29731473045603038633030303710920841123853073076131122257819015965298960150739550659715356370372,0,454203420324264509479850856799199587888367635192874447356786175409662960302587607501525311740,0,-5154537189465936758187796653641117410996369606984066458752546106935926488726405882250577722,0,45162642524456616182036052657908017513924955154692965404287609991990494223455479347496286,0,-314710918784406946416425132682496358965584361684788369792433817350180480412053735499781,0,1785751782370009248666756297798799067791204533325532961070203882055126505298823069369,0,-8410641993331843438589910714330339332779399556470268544821878955690150822773004559,0,33406922428802577456966057843554845579476565193434318145440979487336652350707940,0,-113411717732368294231743693578082082557745773368138181230597350483344374108873,0,332859127810694032419951426191857709053233496747237255853580215061712253741,0,-852974590640300153821873102626951510518949137252408867761670124039973620,0,1925000061465139223359285808893547066250711157635849548027173955550420,0,-3855159564251327858638169943936681956984671546275563061983205840181,0,6897579346215897184213085222800999175294736028651025461413783384,-11075831651468048282801021048304142789449267028935245272155779],[0,31145545591124696412786194699151565146166831254959106445312500000000000000000000000000000000000000000,0,-50354301816093702554279982432285707478523293448133210493077921059889665497998222708693790038935317021,0,24422969608618400159092858602518108178166241417216327841122589821524528085888922253462087166320653238,0,-5640804714844092648220582587264785693103922822389915930900915420391407158464485415896888339165225229,0,759977009301570169864548069962366383488744376602430215990625801828029813831602567026330928550473375,0,-67019264156001488937721080050392617396116328476073045821889649543293461469709552582053709000768558,0,4167416844853574884926627988037107374878536633482202909841448121338756037749823379154219087439331,0,-192503900744939383025942449555222762235352304654765213987925375919509007714940650926691334486634,0,6865347366017043756476408208678485562053075812944332497434378740474691226024428287659161281846,0,-194727951914635467046125089718996232308160574317506736414184747934442383003624271938570841172,0,4497497097504462371820041471379064696479090985453496924106961393634442332536734380206654869,0,-86220842246699331739321300587980780460961949262963008226183110421041977970695612150437627,0,1393968296566071385712214734070312842642108101543258827603988006415302855664400093506586,0,-19262279065775743438580277211761078530112561516331572400441157345088924663364922141989,0,230114257293537127789159249058135989058234479442279483370890427271473363550724894942,0,-2400227817809691389316052541093281860637246361758245446407712787796767250965941656,0,22048570245593783706502199200192878962262579029446101664723585602174550126133454,0,-179731979395757299738547819189248822457312101741640301056338335296863103858112,0,1308919743097753733828058630128971280224123762887202588657833061406263703563,-8517145634538405476378511428994901601454085233188678374539597806808162435]]
def j2 : Triple := ![[10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,-27758262083542611003637099388884500465655023490454949328937424026798638895981163887682896529440768063,0,12842018564977322929757516146973637702843464532601715790100667134874439842379510937445018665392545460,0,-2376480780055735436121354272625064460692112019897022977104182224864412165033844988689117143818923995,0,235596344033174600729847058378514614910965921587821476339905369495635068125569703308419444542624066,0,-14532766807994068849437888775912254682564157987930444695692441384328194528433922403679488248498915,0,611218711901982336084170864909992341644687007549612910015581607373603115692011010153423640790598,0,-18644361753121484715349354458047027657064492602857729476717847720146832079834245658570910290982,0,431279233269603459924817027193861630346755118731813597312814535631005072373575142771451678737,0,-7824550319141805683456808336878996563199427125822497092498531822739237614766803679898896086,0,114313641286634326792069234070283898750087362881016965723848360415720733771050483762734054,0,-1373657149159512037968172492971326620948938679535787995086877983756020955611228073959554,0,13815338825833956451693006679937823959722360844681640446097916378110560769279994015747,0,-117996860277058710490084787023035816889538835985258051517666418946013558505642233272,0,866504701747553987550993731068354757701486531855971511943996275564683295852730229,0,-5529348185685178546322691736095636359106486101213853432615026340452423205923122,0,30944575824477826650396742424162264433642061637775589893905661117940569126638,0,-153113662352925523374188775036798164906823337178287846178431786397091356100,0,674630026692628298031832916496104213141539350984483891871961676167443176,0,-2654356778404654617695119775124222777348623779261328257691357292342387],[10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,-11915947363574045235635008364448310281475699707596567020126337272371874650674430928809499619092093781,0,2366496692857787323215748517236947066228482180388582568775621792638150348464755453162771048248773840,0,-187993666854436319598456958426534157096904081466035681956208921233259600228731024781886353625385093,0,8000437996152635129135723469371313485639948251566662806055613067522006545873947125834308591849050,0,-211850662328205800060468226931851750356785391046943448835565710760614426333261181277162248072812,0,3824850517032120010799195602227703286546787486445534249339056185063788522908915913149357762381,0,-50084304873070015654176476114410621050074504389422595331061877061839764948581646333965079229,0,497334950507247799451024979434814889397141737065375007371328360807632189689366495145484555,0,-3873344504777822017718596233390259466625581134799531323729335782359609006518971459274518,0,24291878547327002174662102992211397730543932242107252898413214325705142411388639043451,0,-125307682308347229180336573687008808405480369210184403919136677199962327431283569292,0,540999908202073984223681232141313407090859101277537132669362573906638668630848672,0,-1983546593795170456376447826129854992401156596100278567386712821972738021144030,0,6252866879592550008894869538070817832666698013146995754748352373111446595398,0,-17128467266358692697523331508237326899597943052113117338655340692360196374,0,41149579508998225380879818960627985215629775778423783212585784738450505,0,-87403961401502309904545266924938899712388451105139596230377665451242,0,165317619591771279613275162626416752345512044411882996913460252909,0,-279788165107130785208363808576511966488151433574446236566026391],[10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0,-48502250508441350744997435693550847380937229241373086405898628367168669637936057742466644526757590938,0,39207805073059987780928514968875960515327715265443065408493242861374699809000768649235501144649904510,0,-12677778556931287756271487480468315936436697542032638660728037180608278998970833556188221941122903455,0,2196074255210097876816882403182804815864926848092381971683659015480259632395087892416438894602433513,0,-236698985914086512002617825299622337079425706795280345118399784469387783942084397624089718322524379,0,17394596227119779765012482020907851807552923734503892395796852804494269094247560013014868599153721,0,-927117652418628944492520522695777249188328526816785634099581986277275730022325020220866698346256,0,37472743857005331015225910705730670722534774986862865347329128819998436656258053234021854953449,0,-1187916607706620469941396384297771020677989605274908796414464241132598446052909075831691302413,0,30324541521118082780518123691662429222529706969430647077290223406998412174064820456464706211,0,-636713640437619213100182837652772311267446919418146444892827723933727394859166647708236080,0,11189146554582268065382636206257499705813300916929840056531852028628179998321163632800001,0,-166984242820311568975306928899417819682223776508261581174888655630535921432617834038919,0,2142622110114590150535035646824419955919751650499758084125448663923141329100317986919,0,-23890113639012197685413053156689900618048574773052254498685803259574620442376405125,0,233613765402117139769792966653016644066608517863278305159760744928494828611164888,0,-2019749264127225396805138767705978496036808572237432502395060351383846835919797,0,15549584884593454289087796320726505621954375092346820717883676905111767248204,0,-106618266498469647516407960483904448957170067617029905726623290407774341921]]
theorem ok2 : certify T x2 s2 c2 l2 j2 := by decide +kernel
end
end Step

namespace Step
open OpenProblems.QEDM045
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def dst : R3 := ![(2668144838096103/1125899906842624),(1655296579072493/1125899906842624),(3586284880343995/1125899906842624)]
def vel : R3 := ![(567737333963648874174046202151903966452137525265470202867728826291070475430938486610149083375419123/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(-3016174891115169379591979661530420354899413393242837822260645947872848035557748454030272966136996259/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(2782906417739759762942070435012886102154334927622487463550113676310723514839684658840434669026811961/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)]
def mx : R3 := ![(14121659126404257628073674557110956907401873269968601088/76232713743407726829933516293908190729215696029),(-11662613510119508553048001009624774617178811426934882304/76232713743407726829933516293908190729215696029),(-15521138210839687432190217466288820539075565318658064384/76232713743407726829933516293908190729215696029)]
def my : R3 := ![(-36121165006048965085390374484107116966743964404120813568/686094423690669541469401646645173716562941264261),(-33814588653744570782569768868848582898884984216552996864/686094423690669541469401646645173716562941264261),(-29279956670909853566861746188182062659830075001357205504/686094423690669541469401646645173716562941264261)]
def mz : R3 := ![(31339946097043414171186214383036757674538565632/228698141230223180489800548881724572187647088087),(-166497344549928464468729824654472018117858951168/228698141230223180489800548881724572187647088087),(153620577523377146318441352897313024274600034304/228698141230223180489800548881724572187647088087)]
def src : R3 := ![(2652839157010665/1125899906842624),(3476234512995255/2251799813685248),(7013353389009475/2251799813685248)]
def ix : R3 := ![(118991097591502042793835043851402372801963334041600000000/472743923897766407709217346316139545827191290989),(-292701788427560751870858877709934261642450278809600000000/1418231771693299223127652038948418637481573872967),(-358683226600268816676179000657269799822835266355200000000/1418231771693299223127652038948418637481573872967)]
def iy : R3 := ![(-18592358998672193210267044852006543250214092800000000000/472743923897766407709217346316139545827191290989),(-56044254156292018451118552413464620686475526144000000000/1418231771693299223127652038948418637481573872967),(-45734654441806351634356116081411013917475340288000000000/1418231771693299223127652038948418637481573872967)]
def inA : R3 := ![(3518400145354931/1801439850948198400000000),(-6543738066638963/7205759403792793600000000),(-4572521526693703/3602879701896396800000000)]
def inB : R3 := ![(-3518400145354931/281474976710656000000000),(-4572521526693703/562949953421312000000000),(-6543738066638963/1125899906842624000000000)]
def b0 : R3 := ![(1516329755333187/604462909807314587353088),(-1394807195170527/1208925819614629174706176),(-4260823452511677/2417851639229258349412352)]
def b1 : R3 := ![(-5930396359925283/604462909807314587353088),(-7198608646055805/1208925819614629174706176),(-2691151904399991/604462909807314587353088)]
def b2 : R3 := ![(2468626440166335/18014398509481984),(-6557441830000687/9007199254740992),(6050294698235107/9007199254740992)]
def p0 : R3 := ![(2652839157010665/1125899906842624),(3476234512995255/2251799813685248),(7013353389009475/2251799813685248)]
def y0 : R3 := ![(11848943329156210575357311094665260098552288728656989445684211398143884481693214287821635537925725073/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(1470198699735630538446716730388023415086552674619713529088856698583754975484070523999253374422758399/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(1990788023511489359564004481790500413680803402818816157340694782064242443570912446436229962383856307/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)]
def p1 : R3 := ![(4244542654735464145354931/1801439850948198400000000),(11123950435041077933361037/7205759403792793600000000),(11221365417842638473306297/3602879701896396800000000)]
def y1 : R3 := ![(23697886684165181097291926568009565633959185612174071671803242775796618344451122333178027094638957757/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(14701986984270869437950262453141318839444326822944960760575754172202154810675971276502380832487433503/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(6370521671880523456756494646424869819319874045616846976879141166769596503372325858644537713629269199/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)]
def p2 : R3 := ![(663209785734266104645069/281474976710656000000000),(869058623676292223306297/562949953421312000000000),(3506676687960999433361037/1125899906842624000000000)]
def y2 : R3 := ![(23697886562895919738956675216562798667341697614470591741299230251495710697066525924717071426216835233/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(14701986935315303177196503318363845937388592593779496231529891196661965224307315026246693121347791243/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),(6370521667197676687997928917895783117433977902034227024805168185307315948964421841772100494295795111/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)]
lemma start0 : curve x0 0 = p0 := by
  funext k; fin_cases k <;> norm_num [curve,startVal,x0,D,p0]
lemma end0 : curve x0 1 = y0 := by
  funext k; fin_cases k <;> norm_num [curve,endVal,x0,D,y0,total]
lemma samp0 {Φ : ℝ → R3 → R3} (hf : IsABCFlow Φ) :
    ‖Φ h p0 - y0‖ ≤ 10*e := by
  have H := approximate hf _ _ _ _ _ _ ok0 h rfl hlim
  rw [start0,end0] at H
  exact H
lemma start1 : curve x1 0 = p1 := by
  funext k; fin_cases k <;> norm_num [curve,startVal,x1,D,p1]
lemma end1 : curve x1 1 = y1 := by
  funext k; fin_cases k <;> norm_num [curve,endVal,x1,D,y1,total]
lemma samp1 {Φ : ℝ → R3 → R3} (hf : IsABCFlow Φ) :
    ‖Φ h p1 - y1‖ ≤ 10*e := by
  have H := approximate hf _ _ _ _ _ _ ok1 h rfl hlim
  rw [start1,end1] at H
  exact H
lemma start2 : curve x2 0 = p2 := by
  funext k; fin_cases k <;> norm_num [curve,startVal,x2,D,p2]
lemma end2 : curve x2 1 = y2 := by
  funext k; fin_cases k <;> norm_num [curve,endVal,x2,D,y2,total]
lemma samp2 {Φ : ℝ → R3 → R3} (hf : IsABCFlow Φ) :
    ‖Φ h p2 - y2‖ ≤ 10*e := by
  have H := approximate hf _ _ _ _ _ _ ok2 h rfl hlim
  rw [start2,end2] at H
  exact H

lemma velEq (i : Fin 3) : vel i = val (s0 (i-1)) 1 + val (c0 (i+1)) 1 := by
  fin_cases i
  · change vel 0 = val (s0 2) 1 + val (c0 1) 1
    norm_num [vel,endVal,s0,c0,D,total,Matrix.cons_val_two]
  · change vel 1 = val (s0 0) 1 + val (c0 2) 1
    norm_num [vel,endVal,s0,c0,D,total,Matrix.cons_val_two]
  · change vel 2 = val (s0 1) 1 + val (c0 0) 1
    norm_num [vel,endVal,s0,c0,D,total,Matrix.cons_val_two]
lemma tiny1 : ‖p1 - p0‖ ≤ r/4 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num [r] : 0 ≤ r/4)]
  intro i; fin_cases i <;> norm_num [Real.norm_eq_abs,p1,p0,r]
lemma tiny2 : ‖p2 - p0‖ ≤ r/4 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num [r] : 0 ≤ r/4)]
  intro i; fin_cases i <;> norm_num [Real.norm_eq_abs,p2,p0,r]
lemma checkmx : rowTest mx y0 y1 y2 dst (1.02) (0) (0.002) ∧ size mx ≤ 1000000000 ∧ |dot mx vel| ≤ 1 := by
  norm_num [rowTest,dot,size,mx,y0,y1,y2,dst,vel,Matrix.cons_val_two]
lemma checkmy : rowTest my y0 y1 y2 dst (0) (0.98) (0.002) ∧ size my ≤ 1000000000 ∧ |dot my vel| ≤ 1 := by
  norm_num [rowTest,dot,size,my,y0,y1,y2,dst,vel,Matrix.cons_val_two]
lemma checkmz : rowTest mz y0 y1 y2 dst (0) (0) (1/10^9) ∧ size mz ≤ 2 ∧ 0.4 ≤ dot mz vel := by
  norm_num [rowTest,dot,size,mz,y0,y1,y2,dst,vel,Matrix.cons_val_two]
end
end Step

namespace Step
open OpenProblems.QEDM045
noncomputable section
set_option maxHeartbeats 2000000

def source : Set R3 := {x | ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ x = mix u v p0 p1 p2}
def window := Set.Icc (h-r) (h+r)
lemma hmem : h ∈ window := by unfold window; constructor <;> linarith [rpos]
lemma limits (t : ℝ) (ht : t ∈ window) : t ∈ Set.Icc (0:ℝ) (1/4) := by
  have H : 0 < h-r ∧ h+r < 1/4 := by norm_num [h,T,D,r]
  exact ⟨H.1.le.trans ht.1,ht.2.trans H.2.le⟩

variable {Φ : ℝ → R3 → R3}
lemma sampleMix (hf : IsABCFlow Φ) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    ‖Φ h (mix u v p0 p1 p2) - mix u v y0 y1 y2‖ ≤ 53*e := by
  have H := dist_triangle (Φ h (mix u v p0 p1 p2))
    (mix u v (Φ h p0) (Φ h p1) (Φ h p2)) (mix u v y0 y1 y2)
  simp only [dist_eq_norm] at H
  linarith [flowMix hf hu hv p0 p1 p2 tiny1 tiny2 h hlim,
    mixError hu hv _ _ _ _ _ _ (samp0 hf) (samp1 hf) (samp2 hf)]

lemma velClose (hf : IsABCFlow Φ) : ‖abc (Φ h p0) - vel‖ ≤ 36*e := by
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
  linarith [lip (Φ h p0) y0,samp0 hf]

lemma speed (x : R3) : ‖abc x‖ ≤ 2 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  intro i
  rw [Real.norm_eq_abs,show abc x i = Real.sin (x (i-1))+Real.cos (x (i+1)) by fin_cases i <;> rfl]
  exact (abs_add_le _ _).trans ((add_le_add (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)).trans (by norm_num))

lemma move (hf : IsABCFlow Φ) (x : R3) (s t : ℝ) :
    ‖Φ t x - Φ s x‖ ≤ 2*|t-s| := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun a => Φ a x) (f' := fun a => abc (Φ a x))
    (fun a _ => ((hf x).2 a).hasDerivWithinAt) (fun _ _ => speed _)
    (convex_univ) (Set.mem_univ s) (Set.mem_univ t)

lemma tube (hf : IsABCFlow Φ) (x : R3) (hx : x ∈ source) (t : ℝ) (ht : t ∈ window) :
    ‖abc (Φ t x) - vel‖ ≤ 1/10^6 := by
  have small : ‖x-p0‖ ≤ r/2 := by
    obtain ⟨u,v,hu,hv,rfl⟩ := hx
    exact (mixNear hu hv _ _ _).trans (by linarith [tiny1,tiny2])
  have diff : |t-h| ≤ r := by rw [abs_le];constructor <;> linarith [ht.1,ht.2]
  have A := dist_triangle (Φ t x) (Φ h x) (Φ h p0)
  have B := dist_triangle (abc (Φ t x)) (abc (Φ h p0)) vel
  simp only [dist_eq_norm] at A B
  have K : 6*r+36*e ≤ 1/10^6 := by norm_num [r,e]
  linarith [lip (Φ t x) (Φ h p0),move hf x h t,nearFlow hf p0 x h hlim,velClose hf]

lemma rowSpeed (hf : IsABCFlow Φ) (x : R3) (hx : x ∈ source)
    (m : R3) (sm : size m ≤ 1000000000) (sv : |dot m vel| ≤ 1) (t : ℝ) (ht : t ∈ window) :
    |dot m (abc (Φ t x))| ≤ 1001 := by
  have H := (dbound m _).trans (mul_le_mul sm (tube hf x hx t ht) (norm_nonneg _) (by norm_num))
  rw [dsub,abs_le] at H
  rw [abs_le] at sv ⊢
  constructor <;> linarith

lemma normalSpeed (hf : IsABCFlow Φ) (x : R3) (hx : x ∈ source)
    (t : ℝ) (ht : t ∈ window) : 1/3 ≤ dot mz (abc (Φ t x)) := by
  have H := (dbound mz _).trans (mul_le_mul checkmz.2.1 (tube hf x hx t ht) (norm_nonneg _) (by norm_num))
  rw [dsub,abs_le] at H
  linarith [checkmz.2.2]
end
end Step

namespace Step
open OpenProblems.QEDM045
noncomputable section
set_option maxHeartbeats 2000000
variable {Φ : ℝ → R3 → R3}
def view (Φ : ℝ → R3 → R3) (x m : R3) (t : ℝ) := dot m (Φ t x - dst)

theorem dv (hf : IsABCFlow Φ) (x m : R3) (t : ℝ) :
    HasDerivAt (view Φ x m) (dot m (abc (Φ t x))) t := by
  have c (i : Fin 3) := ((hasDerivAt_pi.mp ((hf x).2 t) i).sub_const (dst i)).const_mul (m i)
  exact ((c 0).add (c 1)).add (c 2)

theorem rise (hf : IsABCFlow Φ) (x : R3) (hx : x ∈ source) (s t : ℝ)
    (hs : s ∈ window) (ht : t ∈ window) (st : s ≤ t) :
    (t-s)/3 ≤ view Φ x mz t - view Φ x mz s := by
  rcases st.eq_or_lt with eq|lt
  · subst t; simp
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope _ _ lt
    (fun u _ => (dv hf x mz u).continuousAt.continuousWithinAt) (fun u _ => dv hf x mz u)
  have bound := normalSpeed hf x hx c ⟨hs.1.trans hc.1.le,hc.2.le.trans ht.2⟩
  rw [e,le_div_iff₀ (sub_pos.mpr lt)] at bound
  linarith

lemma along (hf : IsABCFlow Φ) (x : R3) (hx : x ∈ source)
    (m : R3) (sm : size m ≤ 1000000000) (sv : |dot m vel| ≤ 1)
    (t : ℝ) (ht : t ∈ window) : |view Φ x m t - view Φ x m h| ≤ 0.001 := by
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := view Φ x m) (f' := fun a => dot m (abc (Φ a x)))
    (fun a _ => (dv hf x m a).hasDerivWithinAt)
    (C := 1001) (fun a ha => by rw [Real.norm_eq_abs]; exact rowSpeed hf x hx m sm sv a ha)
    (convex_Icc _ _) hmem ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at H
  have diff : |t-h| ≤ r := by rw [abs_le];constructor <;> linarith [ht.1,ht.2]
  exact H.trans ((mul_le_mul_of_nonneg_left diff (by norm_num : (0:ℝ) ≤ 1001)).trans (by norm_num [r]))

theorem rootExists (hf : IsABCFlow Φ) (x : R3) (hx : x ∈ source) :
    ∃ t ∈ window, view Φ x mz t = 0 := by
  have lim : |view Φ x mz h| ≤ 1/10^8 := by
    obtain ⟨u,v,hu,hv,rfl⟩ := hx
    have H := rowCtrl hu hv checkmz.1 _ (sampleMix hf hu hv)
    simp only [mul_zero,add_zero,sub_zero] at H
    exact H.trans (by unfold e; linarith [checkmz.2.1])
  have ord : h-r ≤ h+r := by linarith [rpos]
  have lo := rise hf x hx _ _ (Set.left_mem_Icc.mpr ord) hmem hmem.1
  have hi := rise hf x hx _ _ hmem (Set.right_mem_Icc.mpr ord) hmem.2
  refine intermediate_value_Icc ord
    (f := view Φ x mz) (fun u _ => (dv hf x mz u).continuousAt.continuousWithinAt) ?_
  rw [abs_le] at lim
  change 0 ∈ Set.Icc _ _
  unfold r at *
  constructor <;> linarith

lemma timeControl (hf : IsABCFlow Φ) (x : R3) (hx : x ∈ source)
    (s t : ℝ) (hs : s ∈ window) (ht : t ∈ window) :
    |t-s| ≤ 3*|view Φ x mz t - view Φ x mz s| := by
  rcases le_total s t with l|l
  · rw [abs_of_nonneg (sub_nonneg.mpr l)]
    linarith [rise hf x hx _ _ hs ht l, le_abs_self (view Φ x mz t - view Φ x mz s)]
  · rw [abs_of_nonpos (sub_nonpos.mpr l)]
    linarith [rise hf x hx _ _ ht hs l, neg_le_abs (view Φ x mz t - view Φ x mz s)]

theorem unique (hf : IsABCFlow Φ) (x : R3) (hx : x ∈ source) :
    ∃! t : ℝ, t ∈ window ∧ view Φ x mz t = 0 := by
  obtain ⟨t,ht,eq⟩ := rootExists hf x hx
  refine ⟨t,⟨ht,eq⟩,?_⟩
  rintro s ⟨hs,eq'⟩
  have H := timeControl hf x hx _ _ ht hs
  simpa [eq,eq',sub_eq_zero] using H

open Classical
def τ (hf : IsABCFlow Φ) (x : R3) :=
  if h : x ∈ source then (rootExists hf x h).choose else 0
lemma hits (hf : IsABCFlow Φ) {x : R3} (hx : x ∈ source) :
    τ hf x ∈ window ∧ view Φ x mz (τ hf x) = 0 := by
  rw [τ,dif_pos hx]
  exact (rootExists hf x hx).choose_spec

lemma timeLip (hf : IsABCFlow Φ) {x y : R3} (hx : x ∈ source) (hy : y ∈ source) :
    |τ hf x - τ hf y| ≤ 12*‖x-y‖ := by
  obtain ⟨s,es⟩ := hits hf hx
  obtain ⟨t,et⟩ := hits hf hy
  have H := timeControl hf x hx _ _ t s
  have G := (dbound mz _).trans (mul_le_mul checkmz.2.1
    (nearFlow hf y x _ (limits _ t)) (norm_nonneg _) (by norm_num))
  rw [show dot mz (Φ (τ hf y) x - Φ (τ hf y) y) =
    view Φ x mz (τ hf y) - view Φ y mz (τ hf y) by simp [view,dsub],et,sub_zero] at G
  rw [es,zero_sub,abs_neg] at H
  linarith

def hit (hf : IsABCFlow Φ) (x : R3) := Φ (τ hf x) x
lemma continuousHit (hf : IsABCFlow Φ) : ContinuousOn (hit hf) source := by
  apply LipschitzOnWith.continuousOn (K := 26)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have tri := dist_triangle (hit hf x) (Φ (τ hf y) x) (hit hf y)
  unfold hit at *
  simp only [dist_eq_norm] at *
  norm_num
  linarith [nearFlow hf y x _ (limits _ (hits hf hy).1),move hf x (τ hf y) (τ hf x),timeLip hf hx hy]
end
end Step

namespace Step
open OpenProblems.QEDM045
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

lemma inCoords (u v : ℝ) :
    mix u v p0 p1 p2 = p0 + u • inA + v • inB := by
  have e1 : p1-p0 = inA := by funext i; fin_cases i <;> norm_num [p1,p0,inA]
  have e2 : p2-p0 = inB := by funext i; fin_cases i <;> norm_num [p2,p0,inB]
  rw [mix,e1,e2]
lemma horiz (u v : ℝ) :
    dot ix (mix u v p0 p1 p2 - p0) = u := by
  rw [dotMix]
  norm_num [dot,ix,p1,p2,p0,Matrix.cons_val_two]
lemma recover (x : R3) :
    x = dot mx x • b0 + dot my x • b1 + dot mz x • b2 := by
  funext i
  fin_cases i <;> norm_num [dot,mx,my,mz,b0,b1,b2,Matrix.cons_val_two] <;> ring_nf <;> rfl

def box (p a b : R3) : Set R3 :=
  {x | ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ x = p + u • a + v • b}
lemma sourceBox : box p0 inA inB = source := by
  ext x; simp only [source,box,Set.mem_ofPred_eq,inCoords]

theorem crossing (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    ∃ F : R3 → R3, ContinuousOn F (box p0 inA inB) ∧
    ∀ x ∈ box p0 inA inB,
      (dot ix (x-p0) = -1 → dot mx (F x-dst) ≤ -1) ∧
      (dot ix (x-p0) = 1 → 1 ≤ dot mx (F x-dst)) ∧
      (|dot mx (F x-dst)| ≤ 1 → F x ∈ box dst b0 b1) ∧
      ∃ t ∈ Set.Icc (h-r) (h+r), Φ t x = F x := by
  rw [sourceBox]
  refine ⟨hit hf,continuousHit hf,?_⟩
  intro x hx
  obtain ⟨ht,root⟩ := hits hf hx
  have offX := along hf x hx mx checkmx.2.1 checkmx.2.2 _ ht
  have offY := along hf x hx my checkmy.2.1 checkmy.2.2 _ ht
  obtain ⟨u,v,hu,hv,eq⟩ := hx
  have X : |view Φ x mx h - (u*1.02+v*0)| ≤ 0.003 := by
    rw [eq]
    exact (rowCtrl hu hv checkmx.1 _ (sampleMix hf hu hv)).trans
      (by unfold e; linarith [checkmx.2.1])
  have Y : |view Φ x my h - (u*0+v*0.98)| ≤ 0.003 := by
    rw [eq]
    exact (rowCtrl hu hv checkmy.1 _ (sampleMix hf hu hv)).trans
      (by unfold e; linarith [checkmy.2.1])
  have inU : dot ix (x-p0) = u := by rw [eq,horiz]
  have outV : |dot my (hit hf x - dst)| ≤ 1 := by
    change |view Φ x my (τ hf x)| ≤ 1
    rw [abs_le] at Y offY hv ⊢
    constructor <;> linarith
  rw [abs_le] at X offX
  refine ⟨?_,?_,?_,τ hf x,ht,rfl⟩
  · intro hu'
    change view Φ x mx (τ hf x) ≤ -1
    linarith
  · intro hu'
    change 1 ≤ view Φ x mx (τ hf x)
    linarith
  · intro ux
    refine ⟨_,_,ux,outV,?_⟩
    have H := recover (hit hf x-dst)
    change dot mz (hit hf x-dst) = 0 at root
    rw [root,zero_smul,add_zero] at H
    exact sub_eq_iff_eq_add'.mp H |>.trans (by abel)
end
end Step

open OpenProblems.QEDM045
set_option maxHeartbeats 5000000
theorem solution (Φ : ℝ → R3 → R3) (hf : IsABCFlow Φ) :
    let box := fun p a b : R3 => {x : R3 | ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ x = p + u • a + v • b}
    let dot := fun m x : R3 => m 0*x 0 + m 1*x 1 + m 2*x 2
    let p0 : R3 := ![(2652839157010665/1125899906842624),(3476234512995255/2251799813685248),(7013353389009475/2251799813685248)]
    let inA : R3 := ![(3518400145354931/1801439850948198400000000),(-6543738066638963/7205759403792793600000000),(-4572521526693703/3602879701896396800000000)]
    let inB : R3 := ![(-3518400145354931/281474976710656000000000),(-4572521526693703/562949953421312000000000),(-6543738066638963/1125899906842624000000000)]
    let dst : R3 := ![(2668144838096103/1125899906842624),(1655296579072493/1125899906842624),(3586284880343995/1125899906842624)]
    let b0 : R3 := ![(1516329755333187/604462909807314587353088),(-1394807195170527/1208925819614629174706176),(-4260823452511677/2417851639229258349412352)]
    let b1 : R3 := ![(-5930396359925283/604462909807314587353088),(-7198608646055805/1208925819614629174706176),(-2691151904399991/604462909807314587353088)]
    let ix : R3 := ![(118991097591502042793835043851402372801963334041600000000/472743923897766407709217346316139545827191290989),(-292701788427560751870858877709934261642450278809600000000/1418231771693299223127652038948418637481573872967),(-358683226600268816676179000657269799822835266355200000000/1418231771693299223127652038948418637481573872967)]
    let mx : R3 := ![(14121659126404257628073674557110956907401873269968601088/76232713743407726829933516293908190729215696029),(-11662613510119508553048001009624774617178811426934882304/76232713743407726829933516293908190729215696029),(-15521138210839687432190217466288820539075565318658064384/76232713743407726829933516293908190729215696029)]
    let h : ℝ := 8910356918292225/36028797018963968
    let r : ℝ := 1/10^7
    ∃ F : R3 → R3, ContinuousOn F (box p0 inA inB) ∧
    ∀ x ∈ box p0 inA inB,
      (dot ix (x-p0) = -1 → dot mx (F x-dst) ≤ -1) ∧
      (dot ix (x-p0) = 1 → 1 ≤ dot mx (F x-dst)) ∧
      (|dot mx (F x-dst)| ≤ 1 → F x ∈ box dst b0 b1) ∧
      ∃ t ∈ Set.Icc (h-r) (h+r), Φ t x = F x := by
  have hh : Step.h = (8910356918292225/36028797018963968 : ℝ) := by
    norm_num [Step.h,Step.T,Step.D]
  have proof := Step.crossing Φ hf
  rw [hh] at proof
  exact proof
