-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_int_two
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T13:54:39.074131+00:00
-- url     : https://prove2.me/submissions/a57c3c6f-866d-4020-a44c-a47216d5c6bf

import Mathlib
import Theorems.hex_1f.hex_33.Thm_OfflineStochMatch_Attenuation_proposition_1

noncomputable section
open OfflineStochMatch.Attenuation
namespace TwoProbe
open MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1200000

def wt (z : ℝ) := Real.exp (-(z/2))
lemma wt_pos (z : ℝ) : 0 < wt z := Real.exp_pos _
lemma wt_le {z : ℝ} (hz : 0 ≤ z) : wt z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
lemma wt_lin (z : ℝ) : 1 - z / 2 ≤ wt z := by
  unfold wt
  linarith [Real.add_one_le_exp (-(z/2))]


def Good (W : ℝ → ℝ) : Prop :=
  Continuous W ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ W x) ∧ AntitoneOn W (Set.Icc 0 1)

lemma cubic (W : ℝ → ℝ) (hw : Good W) (a b c : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ 3*a+b) (hc : 0 ≤ 6*a+4*b+3*c) :
    0 ≤ ∫ x in (0 : ℝ)..1, W x * (a*x+b*x^2+c*x^3) := by
  have h1 := proposition_1 W (fun x => x - 3*x^2 + 2*x^3)
    (hw.1.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) hw.2.1 hw.2.2
    (1/2) (by constructor <;> norm_num)
    (fun x hx => by
      rw [show x - 3*x^2 + 2*x^3 = x*(1-x)*(1-2*x) by ring]
      exact mul_nonneg (mul_nonneg hx.1 (by linarith [hx.2])) (by linarith [hx.2]))
    (fun x hx => by
      rw [show x - 3*x^2 + 2*x^3 = x*(1-x)*(1-2*x) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2]))
        (by linarith [hx.1]))
  have h2 := proposition_1 W (fun x => 3*x^2 - 4*x^3)
    (hw.1.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) hw.2.1 hw.2.2
    (3/4) (by constructor <;> norm_num)
    (fun x hx => by
      rw [show 3*x^2 - 4*x^3 = x^2*(3-4*x) by ring]
      exact mul_nonneg (sq_nonneg _) (by linarith [hx.2]))
    (fun x hx => by
      rw [show 3*x^2 - 4*x^3 = x^2*(3-4*x) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith [hx.1]))
  have i1 : (∫ x in (0 : ℝ)..1, x - 3*x^2 + 2*x^3) = 0 := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow]
    · norm_num
    all_goals apply Continuous.intervalIntegrable; fun_prop
  have i2 : (∫ x in (0 : ℝ)..1, 3*x^2 - 4*x^3) = 0 := by
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    · norm_num
    all_goals apply Continuous.intervalIntegrable; fun_prop
  rw [i1,mul_zero] at h1
  rw [i2,mul_zero] at h2
  have h3 : 0 ≤ ∫ x in (0 : ℝ)..1, W x * x^3 :=
    intervalIntegral.integral_nonneg zero_le_one fun x hx =>
      mul_nonneg (hw.2.1 x hx) (pow_nonneg hx.1 _)
  have hr : Continuous W := hw.1
  rw [show (fun x => W x * (a*x+b*x^2+c*x^3)) =
    fun x => a*(W x*(x-3*x^2+2*x^3)) + ((3*a+b)/3)*(W x*(3*x^2-4*x^3)) +
      ((6*a+4*b+3*c)/3)*(W x*x^3) from by funext; ring]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · exact add_nonneg (add_nonneg (mul_nonneg ha h1) (mul_nonneg (by positivity) h2))
      (mul_nonneg (by positivity) h3)
  all_goals apply Continuous.intervalIntegrable; fun_prop

abbrev Edge := ℝ × ℝ
def Valid (e : Edge) := 0 ≤ e.1 ∧ 0 ≤ e.2 ∧ e.1 + e.2 ≤ 1
def Ok (l : List Edge) := ∀ e ∈ l, Valid e
def mass (l : List Edge) := (l.map Prod.snd).sum
def kill (l : List Edge) := (l.map Prod.fst).sum
def coef (e : Edge) (x : ℝ) := 1 - x * (e.1 + e.2) * wt e.1
def C : List Edge → ℝ → ℝ
  | [], _ => 1
  | e::l, x => coef e x * C l x
def B : List Edge → ℝ → ℝ
  | [], _ => 0
  | e::l, x => coef e x * B l x + x * e.2 * wt e.1 * C l x
def val (l : List Edge) : ℝ := ∫ x in (0 : ℝ)..1, C l x + B l x

@[simp] lemma ok_cons (e : Edge) (l : List Edge) : Ok (e::l) ↔ Valid e ∧ Ok l := by
  simp [Ok]
@[simp] lemma mass_cons (e : Edge) (l : List Edge) : mass (e::l) = e.2 + mass l := by
  simp [mass]
@[simp] lemma kill_cons (e : Edge) (l : List Edge) : kill (e::l) = e.1 + kill l := by
  simp [kill]
lemma mass_nonneg {l : List Edge} (h : Ok l) : 0 ≤ mass l := by
  induction l with
  | nil => simp [mass]
  | cons e l ih => exact (mass_cons _ _).symm ▸ add_nonneg ((ok_cons _ _).mp h).1.2.1 (ih ((ok_cons _ _).mp h).2)
lemma kill_nonneg {l : List Edge} (h : Ok l) : 0 ≤ kill l := by
  induction l with
  | nil => simp [kill]
  | cons e l ih =>
    rw [kill_cons]
    exact add_nonneg ((ok_cons _ _).mp h).1.1 (ih ((ok_cons _ _).mp h).2)
lemma mass_mem {l : List Edge} (h : Ok l) {e : Edge} (he : e ∈ l) : e.2 ≤ mass l := by
  induction l with
  | nil => simp at he
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := (ok_cons _ _).mp h
    rw [mass_cons]
    rcases List.mem_cons.mp he with rfl|he
    · exact le_add_of_nonneg_right (mass_nonneg hl)
    · exact (ih hl he).trans (le_add_of_nonneg_left ha.2.1)
lemma kill_mem {l : List Edge} (h : Ok l) {e : Edge} (he : e ∈ l) : e.1 ≤ kill l := by
  induction l with
  | nil => simp at he
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := (ok_cons _ _).mp h
    rw [kill_cons]
    rcases List.mem_cons.mp he with rfl|he
    · exact le_add_of_nonneg_right (kill_nonneg hl)
    · exact (ih hl he).trans (le_add_of_nonneg_left ha.1)
@[fun_prop] lemma coef_cont (e : Edge) : Continuous (coef e) := by unfold coef; fun_prop
@[fun_prop] lemma C_cont (l : List Edge) : Continuous (C l) := by
  induction l with
  | nil => exact continuous_const
  | cons e l ih => exact (coef_cont e).mul ih
@[fun_prop] lemma B_cont (l : List Edge) : Continuous (B l) := by
  induction l with
  | nil => exact continuous_const
  | cons e l ih =>
    change Continuous (fun x => coef e x * B l x + x * e.2 * wt e.1 * C l x)
    fun_prop
lemma Good.mul {U W} (u : Good U) (w : Good W) : Good (fun x => U x * W x) := by
  refine ⟨u.1.mul w.1, fun x hx => mul_nonneg (u.2.1 x hx) (w.2.1 x hx), ?_⟩
  intro x hx y hy hxy
  exact mul_le_mul (u.2.2 hx hy hxy) (w.2.2 hx hy hxy) (w.2.1 y hy) (u.2.1 x hx)
lemma coef_good {e : Edge} (h : Valid e) : Good (coef e) := by
  obtain ⟨hz,hf,hy⟩ := h
  have hu := wt_pos e.1
  refine ⟨coef_cont e, fun x hx => sub_nonneg.mpr ?_, ?_⟩
  · exact mul_le_one₀ (mul_le_one₀ hx.2 (by positivity) hy) hu.le (wt_le hz)
  · intro x hx y hy hxy
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxy
      (by positivity)) hu.le) _
lemma C_good {l : List Edge} (h : Ok l) : Good (C l) := by
  induction l with
  | nil => exact ⟨continuous_const, fun _ _ => zero_le_one, fun _ _ _ _ _ => le_rfl⟩
  | cons e l ih =>
    obtain ⟨he,hl⟩ := (ok_cons _ _).mp h
    exact (coef_good he).mul (ih hl)
lemma B_nonneg {l : List Edge} (h : Ok l) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ B l x := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    obtain ⟨he,hl⟩ := (ok_cons _ _).mp h
    exact add_nonneg (mul_nonneg ((coef_good he).2.1 x hx) (ih hl))
      (mul_nonneg (mul_nonneg (mul_nonneg hx.1 he.2.1) (wt_pos _).le) ((C_good hl).2.1 x hx))


lemma allocateAux (l : List Edge) (hl : Ok l) (U V : ℝ → ℝ) (hu : Continuous U) (hv : Continuous V)
    (M : ℝ)
    (h : ∀ e ∈ l, ∀ W, Good W → 0 ≤ ∫ x in (0:ℝ)..1,
      W x * (U x * coef e x + M * V x * x * wt e.1))
    (W : ℝ → ℝ) (hw : Good W) :
    0 ≤ ∫ x in (0:ℝ)..1, W x * (mass l * U x * C l x + M * V x * B l x) := by
  induction l generalizing W with
  | nil => simp [mass,B]
  | cons e l ih =>
    obtain ⟨he,hl⟩ := (ok_cons _ _).mp hl
    have hi := ih hl (fun a ha => h a (List.mem_cons_of_mem e ha))
      (fun x => W x * coef e x) (hw.mul (coef_good he))
    have hj := h e List.mem_cons_self (fun x => W x * C l x) (hw.mul (C_good hl))
    have hw' := hw.1
    rw [show (fun x => W x * (mass (e::l) * U x * C (e::l) x + M * V x * B (e::l) x)) =
      fun x => W x * coef e x * (mass l * U x * C l x + M * V x * B l x) +
        e.2 * (W x * C l x * (U x * coef e x + M * V x * x * wt e.1)) from by
          funext x; rw [mass_cons,C,B]; ring]
    rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul]
    · exact add_nonneg hi (mul_nonneg he.2.1 hj)
    all_goals apply Continuous.intervalIntegrable; fun_prop

lemma B_zero {l : List Edge} (hl : Ok l) (hm : mass l = 0) (x : ℝ) : B l x = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨he,hl⟩ := (ok_cons _ _).mp hl
    have h0 := mass_nonneg hl
    rw [mass_cons] at hm
    rw [B,ih hl (by linarith [he.2.1]),show e.2 = 0 by linarith [he.2.1]]
    ring

lemma allocate (l : List Edge) (hl : Ok l) (U V : ℝ → ℝ) (hu : Continuous U) (hv : Continuous V)
    (hu0 : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ U x)
    (h : ∀ e ∈ l, ∀ W, Good W → 0 ≤ ∫ x in (0:ℝ)..1,
      W x * (U x * coef e x + mass l * V x * x * wt e.1)) :
    0 ≤ ∫ x in (0:ℝ)..1, U x * C l x + V x * B l x := by
  rcases (mass_nonneg hl).eq_or_lt with hm|hm
  · apply intervalIntegral.integral_nonneg zero_le_one
    intro x hx
    rw [B_zero hl hm.symm, mul_zero,add_zero]
    exact mul_nonneg (hu0 x hx) ((C_good hl).2.1 x hx)
  apply nonneg_of_mul_nonneg_right _ hm
  have hh := allocateAux l hl U V hu hv (mass l) h (fun _ => 1)
    ⟨continuous_const, fun _ _ => zero_le_one, fun _ _ _ _ _ => le_rfl⟩
  rw [← intervalIntegral.integral_const_mul]
  refine hh.trans_eq (intervalIntegral.integral_congr fun x _ => ?_)
  ring

lemma certificate (z f M t T J : ℝ)
    (_hz : 0 ≤ z) (hf : 0 ≤ f) (hM : 0 ≤ M) (hMf : M + f ≤ 1) (_ht : 0 ≤ t)
    (_hJ : J ≤ 1) (hJ' : J ≤ f+t) (hT : 1+t/2+(t/2)^2/2 ≤ T) :
    0 ≤ z^2*(2*T-J+M) - 2*z*f*M + f^2*(4*T-3*J-3*M) := by
  have h1 : 2*M^2 ≤ 2*T-J+M := by
    nlinarith [sq_nonneg t,mul_nonneg hM (show 0 ≤ 1-M by linarith)]
  have h2 : 1/2 ≤ 4*T-3*J-3*M := by nlinarith [sq_nonneg (t-1)]
  nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg z),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg f), sq_nonneg (2*z*M-f)]

lemma comparison (z f M : ℝ) (hz : 0 ≤ z) (hf : 0 ≤ f) (hM : 0 ≤ M)
    (hMf : M+f ≤ 1) (e : Edge) (he : Valid e) (he' : e.2 ≤ f) (W : ℝ → ℝ) (hw : Good W) :
    0 ≤ ∫ x in (0:ℝ)..1, W x *
      (x*(z^2*(1-x)+f^2*x) * coef e x + M * (x*(z+f)*(z-x*(z+f))) * x * wt e.1) := by
  let a := wt e.1
  let Y := e.1 + e.2
  have ha : 0 < a := wt_pos _
  have hau : a ≤ 1 := wt_le he.1
  have hY : Y ≤ 1 := he.2.2
  let d := -z^2 + f^2 - Y*a*z^2 + M*(z+f)*z*a
  let g := (z^2-f^2)*Y*a - M*(z+f)^2*a
  have hd : 0 ≤ 3*z^2 + d := by
    have ht : Y*a ≤ 1 := mul_le_one₀ hY ha.le hau
    unfold d
    nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg z),sq_nonneg z,sq_nonneg f,
      show 0 ≤ M*(z+f)*z*a by positivity]
  have hg : 0 ≤ 6*z^2+4*d+3*g := by
    have hp := certificate z f M e.1 (Real.exp (e.1/2)) Y hz hf hM hMf he.1 hY
      (by dsimp [Y]; linarith) (Real.quadratic_le_exp_of_nonneg (by linarith [he.1]))
    have hh : Real.exp (e.1/2)*a = 1 := by
      dsimp [a,wt]; rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    unfold d g
    nlinarith only [mul_nonneg hp ha.le,congrArg (fun u => (2*z^2+4*f^2)*u) hh]
  refine (cubic W hw (z^2) d g (sq_nonneg _) hd hg).trans_eq
    (intervalIntegral.integral_congr fun x _ => ?_)
  unfold d g Y a coef
  ring

lemma val_diff (l r : List Edge) (U : ℝ → ℝ) (hc : Continuous U)
    (h : 0 ≤ ∫ x in (0:ℝ)..1, U x) (b : ℝ)
    (he : ∀ x ∈ Set.Icc (0:ℝ) 1, U x ≤ C l x + B l x + b - (C r x + B r x)) :
    val r ≤ val l + b := by
  have ht : 0 ≤ ∫ x in (0:ℝ)..1, C l x + B l x + b - (C r x + B r x) :=
    h.trans (intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) he)
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_add,intervalIntegral.integral_const,
    sub_zero,one_smul,sub_nonneg] at ht
  · exact ht
  all_goals apply Continuous.intervalIntegrable; fun_prop

lemma halves (l : List Edge) (hl : Ok l) (z f : ℝ) (hz : 0 ≤ z) (hf : 0 ≤ f)
    (hF : mass l + f ≤ 1) (hmax : ∀ e ∈ l, e.2 ≤ f) :
    val ((z/2,f/2)::(z/2,f/2)::l) ≤ val ((z,f)::l) := by
  let U := fun x : ℝ => x*(z^2*(1-x)+f^2*x)
  let V := fun x : ℝ => x*(z+f)*(z-x*(z+f))
  have hU : Continuous U := by unfold U; fun_prop
  have hV : Continuous V := by unfold V; fun_prop
  have h := allocate l hl U V hU hV (fun x hx =>
    mul_nonneg hx.1 (add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx.2))
      (mul_nonneg (sq_nonneg _) hx.1)))
    (fun e he => comparison z f _ hz hf (mass_nonneg hl) hF e (hl e he) (hmax e he))
  have ha := wt_pos z
  have h' := mul_nonneg (show 0 ≤ wt z/4 by positivity) h
  rw [← intervalIntegral.integral_const_mul] at h'
  refine (val_diff _ _ _ (Continuous.mul continuous_const (by fun_prop)) h' 0 ?_).trans_eq (add_zero _)
  intro x hx
  have hs : wt (z/2)^2 = wt z := by
    unfold wt; rw [sq,←Real.exp_add]; congr 1; ring
  have hdiff : 0 ≤ wt (z/2) - wt z - z/4 * wt z := by
    have hi := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (z/4)) ha.le
    have eq : Real.exp (z/4) * wt z = wt (z/2) := by
      unfold wt; rw [←Real.exp_add]; congr 1; ring
    rw [eq] at hi
    linarith
  have h0 : 0 ≤ x * (z * C l x + (z+f) * B l x) :=
    mul_nonneg hx.1 (add_nonneg (mul_nonneg hz ((C_good hl).2.1 x hx))
      (mul_nonneg (add_nonneg hz hf) (B_nonneg hl hx)))
  dsimp [C,B,coef,U,V]
  nlinarith only [mul_nonneg h0 hdiff,congrArg
    (fun r : ℝ => x^2/4*((z^2-f^2)*C l x + (z+f)^2*B l x)*r) hs]

lemma turn_cert (z f M t J : ℝ)
    (hz : 0 ≤ z) (hf : 0 ≤ f) (hy : z+f ≤ 1) (ht : 0 ≤ t)
    (hJ : J ≤ 1) (hJ' : J ≤ f+t) (hM : z+f+M+t ≤ 2) :
    (z+f)*M ≤ (2-z)*(3/2*(1+t/2)-J) := by
  have ht' : t ≤ 1 ∨ 1 ≤ t := le_total _ _
  by_cases h : z+f ≤ 1/2
  · have hg : 3/4 ≤ 3/2*(1+t/2)-J := by rcases ht' with h'|h' <;> linarith
    nlinarith only [mul_le_mul_of_nonneg_left (show M ≤ 2 by linarith) (add_nonneg hz hf),
      mul_le_mul_of_nonneg_left hg (show 0 ≤ 2-z by linarith), h, hf]
  · have hg : 3/2 - f - t/4 ≤ 3/2*(1+t/2)-J := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left hg (show 0 ≤ 2-z by linarith),
      mul_le_mul_of_nonneg_left (show M ≤ 2-z-f-t by linarith) (add_nonneg hz hf),
      mul_nonneg ht (show 0 ≤ z+f-(2-z)/4 by linarith), mul_nonneg hz (show 0 ≤ 1/2+f by linarith),
      sq_nonneg (1-z-f), hy]

lemma turn (l : List Edge) (hl : Ok l) (z f : ℝ) (hz : 0 ≤ z) (hf : 0 ≤ f)
    (hy : z+f ≤ 1) (hY : z+f+mass l+kill l ≤ 2) (hmax : ∀ e ∈ l, e.2 ≤ f)
    (d : ℝ) (hd : 0 ≤ d) :
    val ((z+d,f-d)::l) ≤ val ((z,f)::l) + d^2 := by
  let U := fun x : ℝ => x*(2-z)
  let V := fun x : ℝ => -x*(z+f)
  have hU : Continuous U := by unfold U; fun_prop
  have hV : Continuous V := by unfold V; fun_prop
  have h := allocate l hl U V hU hV
    (fun x hx => mul_nonneg hx.1 (by linarith)) (by
      intro e he W hw
      have h0 := hl e he
      have hj := turn_cert z f (mass l) e.1 (e.1+e.2) hz hf hy h0.1 h0.2.2
        (by linarith [hmax e he]) (by linarith [kill_mem hl he])
      let b := -((2-z)*(e.1 + e.2) + mass l*(z+f))*wt e.1
      have hb : 0 ≤ 6*(2-z)+4*b := by
        have ha := wt_pos e.1
        have hu : (1+e.1/2)*wt e.1 ≤ 1 := by
          have hi := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (e.1/2)) ha.le
          unfold wt at *
          rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at hi
          linarith
        unfold b
        nlinarith only [mul_le_mul_of_nonneg_right hj ha.le,
          mul_le_mul_of_nonneg_left hu (show 0 ≤ 2-z by linarith)]
      refine (cubic W hw (2-z) b 0 (by linarith) (by linarith) (by linarith)).trans_eq
        (intervalIntegral.integral_congr fun x _ => ?_)
      unfold U V coef b
      ring)
  have ha := wt_pos z
  have h' := mul_nonneg (show 0 ≤ d * wt z/2 by positivity) h
  rw [← intervalIntegral.integral_const_mul] at h'
  refine val_diff _ _ _ (Continuous.mul continuous_const (by fun_prop)) h' (d^2) ?_
  intro x hx
  have hv : wt z * (1-d/2) ≤ wt (z+d) := by
    have ha' := mul_le_mul_of_nonneg_left (wt_lin d) ha.le
    simpa only [wt,← Real.exp_add,show -(z/2) + -(d/2) = -((z+d)/2) by ring] using ha'
  have hC := (C_good hl).2.1 x hx
  have hB := B_nonneg hl hx
  have hC1 : C l x ≤ 1 := by
    have h0 := (C_good hl).2.2 (show (0:ℝ) ∈ Set.Icc 0 1 by simp) hx hx.1
    have heq : C l 0 = 1 := by
      clear * - l
      induction l with
      | nil => rfl
      | cons e l ih => simp [C,coef,ih]
    simpa [heq] using h0
  have he := mul_le_one₀ (mul_le_one₀ hx.2 ha.le (wt_le hz)) hC hC1
  have hf' := mul_le_mul_of_nonneg_left hv (mul_nonneg hx.1
    (add_nonneg (mul_nonneg (add_nonneg hz hd) hC) (mul_nonneg (add_nonneg hz hf) hB)))
  dsimp [C,B,coef,U,V]
  nlinarith only [hf',mul_le_mul_of_nonneg_left he (sq_nonneg d),sq_nonneg d]


lemma keep (x z : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    Real.exp (-(x*z)) ≤ 1 - x*z*wt z := by
  have h := Real.self_le_sinh_iff.mpr (show 0 ≤ x*z/2 by exact div_nonneg (mul_nonneg hx.1 hz) (by norm_num))
  rw [Real.sinh_eq] at h
  have h1 := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(x*z/2))).le
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,sub_mul,←Real.exp_add,←Real.exp_add,add_neg_cancel,Real.exp_zero,
    show -(x*z/2) + -(x*z/2) = -(x*z) by ring] at h1
  have h2 : wt z ≤ Real.exp (-(x*z/2)) := Real.exp_le_exp.mpr (by nlinarith [hx.2])
  linarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hx.1 hz)]

lemma entry (x z f : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hz : 0 ≤ z) (hf : 0 ≤ f) :
    Real.exp (-(x*(z+f))) ≤ 1 - x*(z+f)*wt z + f*(z+f) := by
  have h1 := keep x z hx hz
  have h2 : (1+x*f)*Real.exp (-(x*(z+f))) ≤ Real.exp (-(x*z)) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x*f))
      (Real.exp_pos (-(x*(z+f)))).le
    rw [←Real.exp_add, show x*f + -(x*(z+f)) = -(x*z) by ring] at h
    linarith
  have h3 : wt z - Real.exp (-(x*(z+f))) ≤ z+f := by
    linarith [wt_le hz, Real.add_one_le_exp (-(x*(z+f))),
      mul_le_of_le_one_left (add_nonneg hz hf) hx.2]
  linarith [h2.trans h1, mul_le_mul_of_nonneg_left h3 (mul_nonneg hx.1 hf),
    mul_le_of_le_one_left (mul_nonneg hf (add_nonneg hz hf)) hx.2]

lemma tinyC (l : List Edge) (hl : Ok l) (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ e ∈ l, e.2 ≤ d) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Real.exp (-(x*(kill l+mass l))) ≤ C l x + d*(kill l+mass l) := by
  induction l with
  | nil => simp [kill,mass,C]
  | cons e l ih =>
    obtain ⟨he,hl⟩ := (ok_cons _ _).mp hl
    have h1 : Real.exp (-(x*(e.1+e.2))) ≤ coef e x + d*(e.1+e.2) :=
      (entry _ _ _ hx he.1 he.2.1).trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (h e List.mem_cons_self) (add_nonneg he.1 he.2.1)) _)
    have h2 := ih hl (fun a ha => h a (List.mem_cons_of_mem e ha))
    have h3 : Real.exp (-(x*(kill l+mass l))) ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hx.1 (add_nonneg (kill_nonneg hl) (mass_nonneg hl))))
    have h4 : coef e x ≤ 1 := sub_le_self _ (mul_nonneg
      (mul_nonneg hx.1 (add_nonneg he.1 he.2.1)) (wt_pos _).le)
    rw [kill_cons,mass_cons,C,
      show -(x*(e.1+kill l+(e.2+mass l))) = -(x*(e.1+e.2)) + -(x*(kill l+mass l)) by ring,
      Real.exp_add]
    linarith only [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(x*(kill l+mass l)))).le,
      mul_le_mul_of_nonneg_left h2 ((coef_good he).2.1 x hx),
      mul_le_mul_of_nonneg_left h3 (mul_nonneg hd (add_nonneg he.1 he.2.1)),
      mul_le_mul_of_nonneg_right h4 (mul_nonneg hd (add_nonneg (kill_nonneg hl) (mass_nonneg hl)))]

lemma tinyB (l : List Edge) (hl : Ok l) (d : ℝ) (_hd : 0 ≤ d)
    (h : ∀ e ∈ l, e.2 ≤ d) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    x * (mass l - d*kill l/2) * C l x ≤ B l x := by
  induction l with
  | nil => simp [kill,mass,B]
  | cons e l ih =>
    obtain ⟨he,hl⟩ := (ok_cons _ _).mp hl
    have hi := mul_le_mul_of_nonneg_left (ih hl (fun a ha => h a (List.mem_cons_of_mem e ha)))
      ((coef_good he).2.1 x hx)
    have h1 : coef e x ≤ 1 := sub_le_self _ (mul_nonneg
      (mul_nonneg hx.1 (add_nonneg he.1 he.2.1)) (wt_pos _).le)
    have h2 : (e.2-d*e.1/2)*coef e x ≤ e.2*wt e.1 := by
      have h3 : e.2 - d*e.1/2 ≤ e.2*wt e.1 := by
        linarith only [mul_le_mul_of_nonneg_left (wt_lin e.1) he.2.1,
          mul_le_mul_of_nonneg_right (h e List.mem_cons_self) he.1]
      exact (mul_le_mul_of_nonneg_right h3 ((coef_good he).2.1 x hx)).trans
        (mul_le_of_le_one_right (mul_nonneg he.2.1 (wt_pos _).le) h1)
    rw [kill_cons,mass_cons,C,B]
    linarith only [hi, mul_le_mul_of_nonneg_right h2 (mul_nonneg hx.1 ((C_good hl).2.1 x hx))]

def goal (K L : ℝ) := ∫ x in (0:ℝ)..1, Real.exp (-(x*(K+L))) * (1+x*L)

lemma tiny (l : List Edge) (hl : Ok l) (K L d : ℝ) (hL : 0 ≤ L) (_hL1 : L ≤ 1)
    (hd : 0 ≤ d) (ht : K+L ≤ 2) (hY : kill l + mass l ≤ K+L) (hk : kill l ≤ K + d)
    (h : ∀ e ∈ l, e.2 ≤ d) : goal K L ≤ val l + 10*d := by
  have hk0 := kill_nonneg hl
  have hm0 := mass_nonneg hl
  have hc : Continuous (fun x => Real.exp (-(x*(K+L))) * (1+x*L)) := by fun_prop
  let U := fun x : ℝ => C l x + B l x + 10*d
  have hu : Continuous U := by unfold U; fun_prop
  have hi : (∫ x in (0:ℝ)..1, U x) = val l + 10*d := by
    unfold U val
    rw [intervalIntegral.integral_add,intervalIntegral.integral_const,sub_zero,one_smul]
    all_goals apply Continuous.intervalIntegrable; fun_prop
  rw [← hi]
  apply intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _) (hu.intervalIntegrable _ _)
  intro x hx
  have hx0 := hx.1
  have hC := (C_good hl).2.1 x hx
  have hC1 : C l x ≤ 1 := by
    have hi := (C_good hl).2.2 (show (0:ℝ) ∈ Set.Icc 0 1 by simp) hx hx.1
    have heq : C l 0 = 1 := by
      clear * - l
      induction l with
      | nil => rfl
      | cons e l ih => simp [C,coef,ih]
    simpa [heq] using hi
  have ha : Real.exp (-(x*(kill l+mass l))) ≤ C l x + 2*d := by
    linarith [tinyC l hl d hd h x hx,mul_le_mul_of_nonneg_left (hY.trans ht) hd]
  have hb : x * mass l * C l x ≤ B l x + d := by
    have k2 : kill l ≤ 2 := by linarith
    linarith only [tinyB l hl d hd h x hx,mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hk0 (mul_le_one₀ hx.2 hC hC1)) hd,mul_le_mul_of_nonneg_left k2 hd]
  have hm : x * mass l ≤ 2 := by linarith [mul_le_of_le_one_left hm0 hx.2]
  have hmain : Real.exp (-(x*(kill l+mass l))) * (1+x*mass l) ≤ C l x + B l x + 7*d := by
    linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ 1+x*mass l by positivity),
      hb,mul_le_mul_of_nonneg_left hm hd]
  unfold U
  by_cases h' : L ≤ mass l
  · have hi := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hY hx0))
    exact (mul_le_mul hi (by nlinarith) (by positivity) (Real.exp_pos _).le).trans
      (hmain.trans (by linarith))
  have hg : x*(L-mass l)-d ≤ x*(K+L)-x*(kill l+mass l) := by
    nlinarith only [mul_le_mul_of_nonneg_left hk hx0,mul_le_of_le_one_right hd hx.2]
  have hh : Real.exp (-(x*(K+L))) * (1+x*(L-mass l)-d) ≤ Real.exp (-(x*(kill l+mass l))) := by
    have hh' := mul_le_mul_of_nonneg_left
      (show 1+x*(L-mass l)-d ≤ Real.exp (x*(K+L)-x*(kill l+mass l)) by
        linarith [Real.add_one_le_exp (x*(K+L)-x*(kill l+mass l))])
      (Real.exp_pos (-(x*(K+L)))).le
    rwa [← Real.exp_add,show -(x*(K+L))+(x*(K+L)-x*(kill l+mass l)) = -(x*(kill l+mass l)) by ring] at hh'
  have he : Real.exp (-(x*(K+L))) ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hx0 (by linarith)))
  have hh' : 0 ≤ x*(L-mass l) := mul_nonneg hx0 (by linarith)
  have he' := (Real.exp_pos (-(x*(K+L)))).le
  linarith only [hmain, mul_le_mul_of_nonneg_right hh (show 0 ≤ 1+x*mass l by positivity),
    mul_le_mul_of_nonneg_right he (show 0 ≤ d*(1+x*mass l) by positivity),
    mul_le_mul_of_nonneg_left hm hd, mul_nonneg he' (mul_nonneg hh' (mul_nonneg hx0 hm0))]


def pot (l : List Edge) := (l.map (fun e => e.2^2)).sum
@[simp] lemma pot_cons (e : Edge) (l : List Edge) : pot (e::l) = e.2^2 + pot l := by
  simp [pot]
lemma pot_nonneg (l : List Edge) : 0 ≤ pot l := by
  induction l with
  | nil => simp [pot]
  | cons e l ih =>
    rw [pot_cons]; exact add_nonneg (sq_nonneg _) ih

lemma perm {l r : List Edge} (h : l.Perm r) (x : ℝ) :
    C l x = C r x ∧ B l x = B r x := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons e h ih => simp only [C,B,ih.1,ih.2]; exact ⟨trivial,trivial⟩
  | swap e f l => constructor <;> simp only [C,B] <;> ring
  | trans _ _ i j => exact ⟨i.1.trans j.1,i.2.trans j.2⟩

lemma aux (K L d : ℝ) (hL : 0 ≤ L) (hL1 : L ≤ 1) (hd : 0 < d) (ht : K+L ≤ 2)
    (n : ℕ) (l : List Edge) (hl : Ok l) (hY : kill l+mass l ≤ K+L) (hk : kill l ≤ K+d)
    (hpot : pot l < n*(d^2/2)) :
    goal K L ≤ val l + (10 + mass l)*d := by
  induction n generalizing l with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hpot
    exact absurd hpot (not_lt.mpr (pot_nonneg l))
  | succ n ih =>
    by_cases h : ∀ e ∈ l, e.2 ≤ d
    · exact (tiny l hl K L d hL hL1 hd.le ht hY hk h).trans
        (by nlinarith [mass_nonneg hl])
    push Not at h
    obtain ⟨e,he,hh⟩ := h
    classical
    obtain ⟨⟨z,f⟩,hm,hmax⟩ := l.toFinset.exists_max_image Prod.snd ⟨e,List.mem_toFinset.mpr he⟩
    have hf : d < f := hh.trans_le (hmax e (List.mem_toFinset.mpr he))
    have hmem := List.mem_toFinset.mp hm
    obtain ⟨l₁,l₂,hl12⟩ := List.mem_iff_append.mp hmem
    let r := l₁ ++ l₂
    have hperm : l.Perm ((z,f)::r) := hl12 ▸ List.perm_middle
    have hr : Ok r := fun a ha => hl a (hperm.mem_iff.mpr (List.mem_cons_of_mem _ ha))
    have hmax' : ∀ a ∈ r, a.2 ≤ f := fun a ha => hmax a
      (List.mem_toFinset.mpr (hperm.mem_iff.mpr (List.mem_cons_of_mem _ ha)))
    obtain ⟨hz,hf0,hy⟩ := hl (z,f) hmem
    change 0 ≤ z at hz
    change 0 ≤ f at hf0
    change z+f ≤ 1 at hy
    have hv : val l = val ((z,f)::r) := intervalIntegral.integral_congr
      (fun x _ => congrArg₂ (·+·) (perm hperm x).1 (perm hperm x).2)
    have hpm : mass l = f + mass r := (hperm.map Prod.snd).sum_eq.trans (mass_cons _ _)
    have hpk : kill l = z + kill r := (hperm.map Prod.fst).sum_eq.trans (kill_cons _ _)
    have hpp : pot l = f^2 + pot r :=
      (hperm.map (fun e : Edge => e.2^2)).sum_eq.trans (pot_cons _ _)
    rw [hv,hpm]
    push_cast at hpot
    by_cases hF : mass r + f ≤ 1
    · have ht' : Valid (z/2,f/2) := ⟨by dsimp; linarith,by dsimp; linarith,by dsimp; linarith⟩
      have hi := ih ((z/2,f/2)::(z/2,f/2)::r) (by simp only [ok_cons,ht',hr,and_self])
        (by simp only [kill_cons,mass_cons]; linarith)
        (by simp only [kill_cons]; linarith) (by simp only [pot_cons]; nlinarith)
      simp only [mass_cons] at hi
      linarith only [hi,halves r hr z f hz hf0 hF hmax']
    · have ht' : Valid (z+d,f-d) := ⟨by dsimp; linarith,by dsimp; linarith,by dsimp; linarith⟩
      have hi := ih ((z+d,f-d)::r) (by simp only [ok_cons,ht',hr,and_self])
        (by simp only [kill_cons,mass_cons]; linarith)
        (by simp only [kill_cons]; linarith) (by simp only [pot_cons]; nlinarith)
      simp only [mass_cons] at hi
      linarith only [hi,turn r hr z f hz hf0 hy (by linarith) hmax' d hd.le]

theorem integrated (l : List Edge) (hl : Ok l) (K L : ℝ) (hK : K ≤ 1)
    (hL : 0 ≤ L) (hL1 : L ≤ 1) (hY : kill l+mass l ≤ K+L) (hk : kill l ≤ K) :
    goal K L ≤ val l := by
  by_contra! h
  have hm : 0 < 10+mass l := by linarith [mass_nonneg hl]
  let d := (goal K L - val l)/(10+mass l)/2
  have hd : 0 < d := by unfold d; exact half_pos (div_pos (sub_pos.mpr h) hm)
  obtain ⟨n,hn⟩ := exists_nat_gt (pot l / (d^2/2))
  have ht := aux K L d hL hL1 hd (by linarith) n l hl hY (by linarith)
    ((div_lt_iff₀ (by positivity)).mp hn)
  have heq : (10+mass l)*d = (goal K L - val l)/2 := by
    unfold d; field_simp
  linarith


/- Q and the finite-set recursion through Q_insert are from Shuze Chen,
Prove2Me reduction e3897bad-24e0-4152-9455-839a50d8e207 (Apache-2.0).
The list model and the splitting argument here use only patience two. -/
variable {ι : Type} [DecidableEq ι]

/-- `Q α β D k = Σ_{F ⊆ D, |F| < k} ∏_F α ∏_{D \ F} β`. -/
noncomputable def Q (α β : ι → ℝ) (D : Finset ι) (k : ℕ) : ℝ :=
  ∑ F ∈ D.powerset.filter (fun F => F.card < k), (∏ f ∈ F, α f) * ∏ f ∈ D \ F, β f

lemma Q_empty (α β : ι → ℝ) (k : ℕ) : Q α β ∅ k = if 0 < k then 1 else 0 := by
  unfold Q
  rw [Finset.powerset_empty]
  by_cases h : 0 < k
  · rw [Finset.filter_singleton, if_pos (by simpa using h), if_pos h]; simp
  · rw [Finset.filter_singleton, if_neg (by simpa using h), if_neg h]; simp

lemma Q_insert (α β : ι → ℝ) (D : Finset ι) (g : ι) (hg : g ∉ D) (k : ℕ) :
    Q α β (insert g D) k = β g * Q α β D k + α g * Q α β D (k - 1) := by
  unfold Q
  rw [Finset.powerset_insert, Finset.filter_union, Finset.sum_union]
  · congr 1
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro F hF
      rw [Finset.mem_filter, Finset.mem_powerset] at hF
      have hgF : g ∉ F := fun h => hg (hF.1 h)
      have : insert g D \ F = insert g (D \ F) := by
        rw [Finset.insert_sdiff_of_notMem _ hgF]
      rw [this, Finset.prod_insert (by simp [hg])]
      ring
    · rw [Finset.filter_image, Finset.sum_image]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr
        · ext F
          simp only [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            have hgF : g ∉ F := fun h => hg (h1 h)
            rw [Finset.card_insert_of_notMem hgF] at h2
            omega
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            have hgF : g ∉ F := fun h => hg (h1 h)
            rw [Finset.card_insert_of_notMem hgF]
            omega
        · intro F hF
          rw [Finset.mem_filter, Finset.mem_powerset] at hF
          have hgF : g ∉ F := fun h => hg (hF.1 h)
          rw [Finset.prod_insert hgF]
          have : insert g D \ insert g F = D \ F := by
            rw [Finset.insert_sdiff_insert]
            exact Finset.sdiff_insert_of_notMem hg F
          rw [this]; ring
      · intro F hF F' hF' h
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powerset] at hF hF'
        have hgF : g ∉ F := fun h => hg (hF.1 h)
        have hgF' : g ∉ F' := fun h => hg (hF'.1 h)
        rw [← Finset.erase_insert hgF, ← Finset.erase_insert hgF']
        exact congrArg (fun S => Finset.erase S g) h
  · rw [Finset.disjoint_left]
    intro F h1 h2
    rw [Finset.mem_filter, Finset.mem_powerset] at h1
    rw [Finset.mem_filter, Finset.mem_image] at h2
    obtain ⟨F', _, rfl⟩ := h2.1
    exact hg (h1.1 (Finset.mem_insert_self g F'))


def pair (p y : ι → ℝ) (i : ι) : Edge := (p i * y i, (1-p i) * y i)

omit [DecidableEq ι] in
lemma pair_ok (p y : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (i : ι) :
    Valid (pair p y i) := by
  dsimp [Valid,pair]
  exact ⟨mul_nonneg (hp i).1 (hy i).1, mul_nonneg (sub_nonneg.mpr (hp i).2) (hy i).1,
    by linarith [(hy i).2]⟩

lemma pairs_ok (p y : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (D : Finset ι) :
    Ok (D.toList.map (pair p y)) := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  exact pair_ok p y hp hy i

lemma pair_sums (p y : ι → ℝ) (D : Finset ι) :
    kill (D.toList.map (pair p y)) = ∑ i ∈ D, p i * y i ∧
    kill (D.toList.map (pair p y)) + mass (D.toList.map (pair p y)) = ∑ i ∈ D, y i := by
  induction D using Finset.induction_on with
  | empty => simp [kill, mass]
  | insert i D hi ih =>
    have ht := (Finset.toList_insert hi).map (pair p y)
    have hk : kill ((insert i D).toList.map (pair p y)) =
        p i*y i + kill (D.toList.map (pair p y)) :=
      (ht.map Prod.fst).sum_eq.trans (kill_cons _ _)
    have hm : mass ((insert i D).toList.map (pair p y)) =
        (1-p i)*y i + mass (D.toList.map (pair p y)) :=
      (ht.map Prod.snd).sum_eq.trans (mass_cons _ _)
    rw [hk,hm,Finset.sum_insert hi, Finset.sum_insert hi]
    constructor <;> linarith [ih.1, ih.2]

lemma pair_lower (p y : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (aT : ℝ → ℝ) (ha : aT = expAtt (1/2) ∨ aT = linAtt (1/2))
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (D : Finset ι) :
    let α := fun i => x * y i * aT (p i*y i) * (1-p i)
    let β := fun i => 1 - x * y i * aT (p i*y i)
    let l := D.toList.map (pair p y)
    C l x ≤ Q α β D 1 ∧ C l x + B l x ≤ Q α β D 2 := by
  let α := fun i => x * y i * aT (p i*y i) * (1-p i)
  let β := fun i => 1 - x * y i * aT (p i*y i)
  induction D using Finset.induction_on with
  | empty => simp [Q_empty, C,B]
  | insert i D hi ih =>
    let l := D.toList.map (pair p y)
    let e := pair p y i
    have h0 := pair_ok p y hp hy i
    have h1 := pairs_ok p y hp hy D
    have hh := perm ((Finset.toList_insert hi).map (pair p y)) x
    have hyi : e.1+e.2 = y i := by unfold e pair; dsimp; ring
    have hzi : e.1 = p i * y i := rfl
    have hm : 0 ≤ aT (p i*y i) ∧ aT (p i*y i) ≤ wt e.1 := by
      rw [hzi]
      rcases ha with rfl|rfl
      · simpa only [expAtt,wt,show (1:ℝ)/2*(p i*y i) = p i*y i/2 by ring] using
          (show 0 ≤ wt (p i*y i) ∧ wt (p i*y i) ≤ wt (p i*y i) from ⟨(wt_pos _).le, le_rfl⟩)
      · have hp' := mul_le_one₀ (hp i).2 (hy i).1 (hy i).2
        unfold linAtt
        constructor
        · linarith
        · linarith [wt_lin (p i*y i)]
    have hβ : coef e x ≤ β i := by
      unfold coef β
      rw [hyi]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hm.2 (mul_nonneg hx.1 (hy i).1)) _
    have hα : 0 ≤ α i := mul_nonneg (mul_nonneg (mul_nonneg hx.1 (hy i).1) hm.1)
      (sub_nonneg.mpr (hp i).2)
    have htot : coef e x + x*e.2*wt e.1 ≤ β i + α i := by
      have ht := mul_le_mul_of_nonneg_left hm.2 (mul_nonneg hx.1 h0.1)
      unfold α β coef
      rw [← hzi] at *
      unfold e pair at *
      dsimp at *
      linarith only [ht]
    have hC : 0 ≤ C l x := (C_good h1).2.1 x hx
    have hB : 0 ≤ B l x := B_nonneg h1 hx
    have hβ0 : 0 ≤ β i := ((coef_good h0).2.1 x hx).trans hβ
    change C l x ≤ Q α β D 1 ∧ C l x + B l x ≤ Q α β D 2 at ih
    dsimp only
    rw [hh.1,hh.2,List.map_cons,Q_insert _ _ _ _ hi,Q_insert _ _ _ _ hi,C,B]
    constructor
    · have hq : Q α β D 0 = 0 := by simp [Q]
      change coef e x * C l x ≤ β i * Q α β D 1 + α i * Q α β D 0
      rw [hq,mul_zero,add_zero]; exact mul_le_mul hβ ih.1 hC hβ0
    · change coef e x * C l x + (coef e x * B l x + x * e.2 * wt e.1 * C l x)
        ≤ β i * Q α β D 2 + α i * Q α β D 1
      linarith only [mul_le_mul_of_nonneg_right htot hC, mul_le_mul_of_nonneg_right hβ hB,
        mul_le_mul_of_nonneg_left ih.2 hβ0, mul_le_mul_of_nonneg_left ih.1 hα]

end TwoProbe
open TwoProbe
theorem solution {ι : Type} [DecidableEq ι] (D : Finset ι) (p y : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (aT : ℝ → ℝ) (ha : aT = expAtt (1/2) ∨ aT = linAtt (1/2))
    (K L : ℝ) (hK : K ≤ 1) (hL : 0 ≤ L) (hL1 : L ≤ 1)
    (hY : ∑ i ∈ D, y i ≤ K+L) (hk : ∑ i ∈ D, p i * y i ≤ K) :
    (∫ x in (0:ℝ)..1, Real.exp (-(x*(K+L))) * (1+x*L)) ≤
      ∫ x in (0:ℝ)..1, ∑ F ∈ D.powerset.filter (fun F => F.card < 2),
        (∏ i ∈ F, x * y i * aT (p i*y i) * (1-p i)) *
          ∏ i ∈ D \ F, (1 - x * y i * aT (p i*y i)) := by
  have H := pair_sums p y D
  refine (integrated _ (pairs_ok p y hp hy D) K L hK hL hL1 (H.2.trans_le hY) (H.1.trans_le hk)).trans ?_
  unfold val
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  intro x hx
  exact (pair_lower p y hp hy aT ha x hx D).2

