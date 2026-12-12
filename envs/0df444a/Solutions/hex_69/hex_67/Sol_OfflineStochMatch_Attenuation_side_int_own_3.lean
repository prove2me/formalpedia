-- Prove2me | solution 3 for OfflineStochMatch.Attenuation.side_int_own
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T14:18:07.968126+00:00
-- url     : https://prove2.me/submissions/059a3c42-ab61-4d52-b4c5-b43bf398ad38

import Mathlib
import Theorems.hex_34.hex_4e.Thm_OfflineStochMatch_Attenuation_pb_split_integrals
import Definitions.hex_20.hex_28.Def_OfflineStochMatch_Attenuation_Setting
import Definitions.hex_4a.hex_dc.Def_OfflineStochMatch_Attenuation_SideProb
import Theorems.hex_ce.hex_64.Thm_OfflineStochMatch_Attenuation_sideProb_eq_sum
import Theorems.hex_b9.hex_69.Thm_OfflineStochMatch_Attenuation_side_int_two

noncomputable section
open OfflineStochMatch.Attenuation
namespace ManyProbe
open MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1200000

def wt (z : ℝ) := Real.exp (-(z/2))
lemma wt_pos (z : ℝ) : 0 < wt z := Real.exp_pos _
lemma wt_le {z : ℝ} (hz : 0 ≤ z) : wt z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
lemma wt_lin (z : ℝ) : 1 - z / 2 ≤ wt z := by
  unfold wt
  linarith [Real.add_one_le_exp (-(z/2))]


abbrev Edge := ℝ × ℝ
def Valid (e : Edge) := 0 ≤ e.1 ∧ 0 ≤ e.2 ∧ e.1 + e.2 ≤ 1
def Ok (l : List Edge) := ∀ e ∈ l, Valid e
def mass (l : List Edge) := (l.map Prod.snd).sum
def kill (l : List Edge) := (l.map Prod.fst).sum
def coef (e : Edge) (x : ℝ) := 1 - x * (e.1 + e.2) * wt e.1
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
def U : List Edge → ℕ → ℝ → ℝ
  | [], n, _ => if 0 < n then 1 else 0
  | e::l,n,x => coef e x * U l n x + x * e.2 * wt e.1 * U l (n-1) x
def val (l : List Edge) (k : ℕ) := ∫ x in (0:ℝ)..1, U l (k+1) x

@[fun_prop] lemma U_cont (l : List Edge) (n : ℕ) : Continuous (U l n) := by
  induction l generalizing n with
  | nil => exact continuous_const
  | cons e l ih =>
    change Continuous (fun x => coef e x * U l n x + x*e.2*wt e.1*U l (n-1) x)
    fun_prop

lemma perm {l r : List Edge} (h : l.Perm r) (n : ℕ) (x : ℝ) : U l n x = U r n x := by
  induction h generalizing n with
  | nil => rfl
  | cons e h ih => simp only [U,ih]
  | swap e f l => simp only [U]; ring
  | trans _ _ i j => exact (i n).trans (j n)

lemma coef_pos {e : Edge} (he : Valid e) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ coef e x ∧ 0 ≤ x*e.2*wt e.1 := by
  have hw := wt_pos e.1
  exact ⟨sub_nonneg.mpr (mul_le_one₀ (mul_le_one₀ hx.2 (add_nonneg he.1 he.2.1) he.2.2)
    hw.le (wt_le he.1)), mul_nonneg (mul_nonneg hx.1 he.2.1) hw.le⟩

lemma pos {l : List Edge} (hl : Ok l) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ U l n x ∧ U l (n-1) x ≤ U l n x := by
  induction l generalizing n with
  | nil => simp only [U]; split_ifs <;> norm_num; omega
  | cons e l ih =>
    obtain ⟨he,hr⟩ := (ok_cons _ _).mp hl
    obtain ⟨ha,hb⟩ := coef_pos he hx
    simp only [U]
    exact ⟨add_nonneg (mul_nonneg ha (ih hr _).1) (mul_nonneg hb (ih hr _).1),
      add_le_add (mul_le_mul_of_nonneg_left (ih hr _).2 ha) (mul_le_mul_of_nonneg_left (ih hr _).2 hb)⟩


def q (e : Edge) := e.2*wt e.1 / (1-e.1*wt e.1)
lemma q_spec {e : Edge} (he : Valid e) :
    0 < 1-e.1*wt e.1 ∧ 0 ≤ q e ∧ q e ≤ 1 ∧
    e.2 ≤ 2*q e ∧ q e ≤ 2*e.2 ∧ q e ≤ e.2 + q e * e.1 / 2 ∧
    q e * (1-e.1*wt e.1) = e.2*wt e.1 := by
  obtain ⟨hz,hf,hy⟩ := he
  have hw := wt_pos e.1
  have heq : (1+e.1/2)*wt e.1 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (e.1/2)) hw.le
    unfold wt at *
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
    linarith
  have hp : 0 < 1-e.1*wt e.1 := by nlinarith [mul_le_mul_of_nonneg_right (show e.1 ≤ 1 by linarith) hw.le]
  have hq : 0 ≤ q e := div_nonneg (by positivity) hp.le
  have h1 : q e ≤ 1 := (div_le_iff₀ hp).mpr (by
    linarith [mul_le_one₀ hy hw.le (wt_le hz)])
  have hq' : q e * (1-e.1*wt e.1) = e.2*wt e.1 := div_mul_cancel₀ _ hp.ne'
  have h2 : e.2 ≤ 2*q e := by
    nlinarith only [hq',mul_nonneg hq (mul_nonneg hz hw.le),
      mul_le_mul_of_nonneg_left (show 1/2 ≤ wt e.1 by linarith [wt_lin e.1]) hf]
  have h3 : q e ≤ e.2 + q e * e.1/2 := by
    apply le_of_mul_le_mul_right _ hw
    nlinarith only [hq',mul_le_mul_of_nonneg_left heq hq]
  exact ⟨hp,hq,h1,h2,by nlinarith [mul_le_mul_of_nonneg_left (show e.1 ≤ 1 by linarith) hq],h3,hq'⟩

def J (h : ℝ → ℝ) :=
  Continuous h ∧ ∀ a ∈ Set.Icc (0:ℝ) 1, 0 ≤ ∫ x in (0:ℝ)..a, h x
lemma J.mul {h : ℝ → ℝ} (hh : J h) : J (fun x => (1-x)*h x) := by
  have hc := hh.1
  refine ⟨by fun_prop,?_⟩
  intro a ha
  let g := fun t : ℝ => ∫ x in (0:ℝ)..t, h x
  have hd (t : ℝ) : HasDerivAt g (h t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := a)
    (u' := fun _ : ℝ => (-1:ℝ))
    (fun x _ => (hasDerivAt_id' x).const_sub 1)
    (fun x _ => hd x) (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  have h0 : g 0 = 0 := intervalIntegral.integral_same
  rw [he,h0,mul_zero,sub_zero]
  refine sub_nonneg.mpr (le_trans ?_ (mul_nonneg (sub_nonneg.mpr ha.2) (hh.2 a ha)))
  rw [intervalIntegral.integral_const_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (intervalIntegral.integral_nonneg ha.1
    fun x hx => hh.2 x ⟨hx.1,hx.2.trans ha.2⟩)

lemma J.combo {h g : ℝ → ℝ} (hh : J h) (hg : J g) (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    J (fun x => c*h x + d*g x) := by
  have h1 := hh.1
  have h2 := hg.1
  refine ⟨by fun_prop,?_⟩
  intro a ha
  rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  · exact add_nonneg (mul_nonneg hc (hh.2 a ha)) (mul_nonneg hd (hg.2 a ha))
  all_goals apply Continuous.intervalIntegrable; fun_prop

def pureL (r : List ℝ) : List Edge := r.map (fun p => (0,p))
def I (k : ℕ) (t z f : ℝ) (l : List Edge) (x : ℝ) :=
  x*(t*(2*U l k x - U l (k+1) x) + z^2*(1-x)*U l (k+1) x +
    z*f*(1-2*x)*(U l (k+1) x-U l k x) +
    f^2*x*((U l k x-U l (k-1) x)-(U l (k+1) x-U l k x)))
@[fun_prop] lemma I_cont (k : ℕ) (t z f : ℝ) (l : List Edge) : Continuous (I k t z f l) :=
  by unfold I; fun_prop

def bound (b : ℝ) (r : List ℝ) := ∀ p ∈ r, 0 ≤ p ∧ p ≤ b
lemma unitI (k : ℕ) (hk : 2 ≤ k) (t z f b : ℝ) (ht : 0 ≤ t)
    (hz : 0 ≤ z) (hf : 0 ≤ f) (hb : 0 < b) (hb' : b ≤ 1)
    (r : List ℝ) (hr : bound b r) (hm : r.sum ≤ k - b/2 ∨ z = 0 ∧ f = 0) :
    0 ≤ ∫ x in (0:ℝ)..1, I k t z f (pureL r) x := by
  have hi := pb_split_integrals r b k hk hb hb' hr z f hz hf
  let g := fun s : List ℝ => s.foldr (fun (p : ℝ) g (n : ℕ) (x : ℝ) => (1-x*p)*g n x + x*p*g (n-1) x)
      (fun (n : ℕ) (_ : ℝ) => if 0 < n then (1 : ℝ) else 0)
  have he (s : List ℝ) (n : ℕ) (x : ℝ) : g s n x = U (pureL s) n x := by
    induction s generalizing n with
    | nil => rfl
    | cons p s ih =>
      change (1-x*p)*g s n x + x*p*g s (n-1) x = U ((0,p)::pureL s) n x
      simp [U,coef,wt,ih]
  change 0 ≤ (∫ x in (0:ℝ)..1, x*(2*g r k x - g r (k+1) x)) ∧
    (r.sum ≤ k - b/2 → 0 ≤ ∫ x in (0:ℝ)..1,
      x*(z^2*(1-x)*g r (k+1) x + z*f*(1-2*x)*(g r (k+1) x-g r k x) +
        f^2*x*((g r k x-g r (k-1) x)-(g r (k+1) x-g r k x)))) at hi
  simp only [he] at hi
  have h1 := mul_nonneg ht hi.1
  rw [←intervalIntegral.integral_const_mul] at h1
  rcases hm with hm | ⟨rfl,rfl⟩
  · have h := add_nonneg h1 (hi.2 hm)
    rw [← intervalIntegral.integral_add] at h
    · refine h.trans_eq (intervalIntegral.integral_congr fun x _ => ?_)
      unfold I; ring
    all_goals apply Continuous.intervalIntegrable; fun_prop
  · refine h1.trans_eq (intervalIntegral.integral_congr fun x _ => ?_)
    unfold I; ring

lemma pureI (k : ℕ) (hk : 2 ≤ k) (t z f b : ℝ) (ht : 0 ≤ t)
    (hz : 0 ≤ z) (hf : 0 ≤ f) (hb : 0 < b) (hb' : b ≤ 1)
    (r : List ℝ) (hr : bound b r) (hm : r.sum ≤ k - b/2 ∨ z = 0 ∧ f = 0) :
    J (I k t z f (pureL r)) := by
  refine ⟨by fun_prop,?_⟩
  intro a ha
  rcases ha.1.eq_or_lt with h0|ha0
  · simp [←h0]
  let s := r.map (fun p => a*p)
  have hs : bound b s := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨mul_nonneg ha0.le (hr q hq).1,
      (mul_le_of_le_one_left (hr q hq).1 ha.2).trans (hr q hq).2⟩
  have hm' : s.sum ≤ k - b/2 ∨ z = 0 ∧ f = 0 := hm.imp_left (fun h => by
    apply le_trans _ h
    unfold s
    clear * - r hr ha
    induction r with
    | nil => simp
    | cons p r ih =>
      rw [List.map_cons,List.sum_cons,List.sum_cons]
      exact add_le_add (mul_le_of_le_one_left (hr p (by simp)).1 ha.2)
        (ih (fun q hq => hr q (by simp [hq]))))
  have hi := mul_nonneg (sq_nonneg a) (unitI k hk (t/a) z f b (by positivity) hz hf hb hb' s hs hm')
  rw [←intervalIntegral.integral_const_mul] at hi
  have hOk : Ok (pureL s) := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact ⟨le_rfl,(hs p hp).1,by dsimp; linarith [(hs p hp).2]⟩
  have hscale (r : List ℝ) (n : ℕ) (x : ℝ) :
      U (pureL r) n (a*x) = U (pureL (r.map (fun p => a*p))) n x := by
    induction r generalizing n with
    | nil => rfl
    | cons p r ih =>
      change U ((0,p)::pureL r) n (a*x) =
        U ((0,a*p)::pureL (r.map (fun p => a*p))) n x
      simp only [U,ih,coef]; ring
  have he : 0 ≤ ∫ x in (0:ℝ)..1, I k t z f (pureL r) (a*x) := by
    refine hi.trans (intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) ?_)
    intro x hx
    have hp := pos hOk (k+1) hx
    rw [Nat.add_sub_cancel] at hp
    have hd : 0 ≤ x*(1-a)*(z^2*U (pureL s) (k+1) x + z*f*(U (pureL s) (k+1) x-U (pureL s) k x)) :=
      mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr ha.2))
        (add_nonneg (mul_nonneg (sq_nonneg _) hp.1) (mul_nonneg (mul_nonneg hz hf) (sub_nonneg.mpr hp.2)))
    unfold I
    simp only [hscale]
    unfold s at *
    field_simp
    nlinarith only [hd,mul_nonneg ha0.le hd]
  rw [intervalIntegral.integral_comp_mul_left _ ha0.ne', mul_zero,mul_one,smul_eq_mul] at he
  exact nonneg_of_mul_nonneg_right he (inv_pos.mpr ha0)

lemma liftI (k : ℕ) (hk : 2 ≤ k) (t z f b : ℝ) (ht : 0 ≤ t)
    (hz : 0 ≤ z) (hf : 0 ≤ f) (hb : 0 < b) (hb' : b ≤ 1)
    (l : List Edge) (hl : Ok l) (hmax : ∀ e ∈ l, q e ≤ b)
    (r : List ℝ) (hr : bound b r)
    (hm : (l.map q).sum + r.sum ≤ k - b/2 ∨ z = 0 ∧ f = 0) :
    J (I k t z f (l ++ pureL r)) := by
  induction l generalizing r with
  | nil => exact pureI k hk t z f b ht hz hf hb hb' r hr (by simpa using hm)
  | cons e l ih =>
    obtain ⟨he,hl⟩ := (ok_cons _ _).mp hl
    have hi := ih hl (fun g hg => hmax g (List.mem_cons_of_mem _ hg))
    obtain ⟨hp,hq,_,_,_,_,heq⟩ := q_spec he
    simp only [List.map_cons,List.sum_cons] at hm
    have h₀ := hi r hr (hm.imp_left (fun h => by linarith))
    have h₁ := hi (q e :: r) (by
      intro p hg
      rcases List.mem_cons.mp hg with rfl|h
      · exact ⟨hq,hmax _ (by simp)⟩
      · exact hr p h) (hm.imp_left (fun h => by rw [List.sum_cons]; linarith))
    have hu (n : ℕ) (x : ℝ) :
        U ((e::l) ++ pureL r) n x =
        e.1*wt e.1*((1-x)*U (l ++ pureL r) n x) +
        (1-e.1*wt e.1)*U (l ++ pureL (q e :: r)) n x := by
      have hv : (l ++ pureL (q e :: r)).Perm ((0,q e)::(l ++ pureL r)) := List.perm_middle
      rw [perm hv,List.cons_append,U,U]
      simp only [coef,wt,neg_zero,zero_div,Real.exp_zero]
      unfold wt at heq
      linarith only [congrArg (fun v : ℝ => x*(U (l ++ pureL r) (n-1) x-U (l ++ pureL r) n x)*v) heq]
    convert J.combo h₀.mul h₁ (e.1*wt e.1) (1-e.1*wt e.1)
      (mul_nonneg he.1 (wt_pos _).le) hp.le using 1
    funext x
    unfold I
    simp only [hu]
    ring

lemma val_diff (k : ℕ) (l r : List Edge) (W : ℝ → ℝ) (hc : Continuous W)
    (h : 0 ≤ ∫ x in (0:ℝ)..1, W x)
    (he : ∀ x ∈ Set.Icc (0:ℝ) 1, W x ≤ U l (k+1) x - U r (k+1) x) :
    val r k ≤ val l k := by
  have ht : 0 ≤ ∫ x in (0:ℝ)..1, U l (k+1) x - U r (k+1) x :=
    h.trans (intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) he)
  rw [intervalIntegral.integral_sub,sub_nonneg] at ht
  · exact ht
  all_goals apply Continuous.intervalIntegrable; fun_prop

lemma turn (l : List Edge) (hl : Ok l) (k : ℕ) (hk : 2 ≤ k) (z f : ℝ)
    (hz : 0 ≤ z) (hf : 0 ≤ f) (hy : z+f ≤ 1) (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ f) :
    val ((z+d,f-d)::l) k ≤ val ((z,f)::l) k := by
  have hi := liftI k hk 1 0 0 1 zero_le_one le_rfl le_rfl zero_lt_one le_rfl l hl
    (fun e he => (q_spec (hl e he)).2.2.1) [] (by simp [bound]) (Or.inr ⟨rfl,rfl⟩)
  simp only [pureL,List.map_nil,List.append_nil] at hi
  have hw : 0 ≤ wt z - wt (z+d) := sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  have h := mul_nonneg (mul_nonneg (add_nonneg hz hf) hw) (hi.2 1 (by simp))
  rw [←intervalIntegral.integral_const_mul] at h
  refine val_diff _ _ _ _ (by fun_prop) h ?_
  intro x hx
  have hv : wt z * (1-d/2) ≤ wt (z+d) := by
    have ha' := mul_le_mul_of_nonneg_left (wt_lin d) (wt_pos z).le
    simpa only [wt,← Real.exp_add,show -(z/2) + -(d/2) = -((z+d)/2) by ring] using ha'
  have he : 0 ≤ d*wt (z+d) - (2*z+f)*(wt z-wt (z+d)) := by
    nlinarith only [hv,mul_le_mul_of_nonneg_right (show 2*z+f ≤ 2-d by linarith) hw]
  dsimp [U,coef,I]
  nlinarith only [mul_nonneg (mul_nonneg hx.1 (pos hl k hx).1) he]

lemma sumq (l : List Edge) (hl : Ok l) (b : ℝ) (hm : ∀ e ∈ l, q e ≤ b) :
    (l.map q).sum ≤ mass l + b * kill l / 2 := by
  induction l with
  | nil => simp [mass,kill]
  | cons e l ih =>
    obtain ⟨he,hl⟩ := (ok_cons _ _).mp hl
    specialize ih hl (fun a ha => hm a (List.mem_cons_of_mem _ ha))
    rw [List.map_cons,List.sum_cons,mass_cons,kill_cons]
    nlinarith only [ih,(q_spec he).2.2.2.2.2.1,mul_le_mul_of_nonneg_right (hm e (by simp)) he.1]

lemma halves (l : List Edge) (hl : Ok l) (k : ℕ) (hk : 2 ≤ k) (z f : ℝ)
    (hz : 0 ≤ z) (hf : 0 < f) (hy : z+f ≤ 1)
    (hF : mass l + f ≤ k) (hZ : kill l + z ≤ 1) (hmax : ∀ e ∈ l, q e ≤ q (z,f)) :
    val ((z/2,f/2)::(z/2,f/2)::l) k ≤ val ((z,f)::l) k := by
  let b := q (z,f)
  have hb := q_spec (e := (z,f)) ⟨hz,hf.le,hy⟩
  have hbp : 0 < b := by unfold b; linarith [show f ≤ 2*q (z,f) from hb.2.2.2.1]
  have hs : (l.map q).sum + (0 : ℝ) ≤ k - b/2 := by
    have hi := sumq ((z,f)::l) ((ok_cons _ _).mpr ⟨⟨hz,hf.le,hy⟩,hl⟩) b (by
      intro a ha; rcases List.mem_cons.mp ha with rfl|h; exact le_rfl; exact hmax a h)
    rw [List.map_cons,List.sum_cons,mass_cons,kill_cons] at hi
    change b + (l.map q).sum ≤ f+mass l + b*(z+kill l)/2 at hi
    nlinarith only [hi,hF,mul_le_mul_of_nonneg_left hZ hbp.le]
  have hi := liftI k hk 0 z f b le_rfl hz hf.le hbp hb.2.2.1 l hl hmax [] (by simp [bound])
    (Or.inl (by simpa using hs))
  simp only [pureL,List.map_nil,List.append_nil] at hi
  have ha := wt_pos z
  have h' := mul_nonneg (show 0 ≤ wt z/4 by positivity) (hi.2 1 (by simp))
  rw [← intervalIntegral.integral_const_mul] at h'
  refine val_diff _ _ _ _ (by fun_prop) h' ?_
  intro x hx
  have ha2 : wt (z/2)^2 = wt z := by
    unfold wt; rw [sq,←Real.exp_add]; congr 1; ring
  have hdiff : 0 ≤ wt (z/2) - wt z - z/4 * wt z := by
    have hi := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (z/4)) ha.le
    have eq : Real.exp (z/4) * wt z = wt (z/2) := by
      unfold wt; rw [←Real.exp_add]; congr 1; ring
    rw [eq] at hi
    linarith
  have hp := pos hl (k+1) hx
  rw [Nat.add_sub_cancel] at hp
  have h0 := mul_nonneg hx.1 (add_nonneg (mul_nonneg hz hp.1) (mul_nonneg hf.le (sub_nonneg.mpr hp.2)))
  dsimp [U,coef,I]
  nlinarith only [mul_nonneg h0 hdiff,congrArg
    (fun r : ℝ => x^2/4*((z+f)^2*U l (k+1) x - 2*f*(z+f)*U l k x + f^2*U l (k-1) x)*r) ha2]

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


def S (n : ℕ) (u : ℝ) := ∑ i ∈ Finset.range n, u^i/(i.factorial : ℝ)
lemma S_pos (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ S n u :=
  Finset.sum_nonneg (by intros; positivity)
@[fun_prop] lemma S_cont (n : ℕ) : Continuous (S n) := by unfold S; fun_prop
lemma S_der (n : ℕ) (u : ℝ) : HasDerivAt (S n) (S (n-1) u) u := by
  cases n with
  | zero => rw [show S 0 = fun _ => (0:ℝ) by funext; simp [S]]; exact hasDerivAt_const _ _
  | succ n =>
    have hh (i : ℕ) (_ : i ∈ Finset.range n) :
        HasDerivAt (fun x : ℝ => x^(i+1)/((i+1).factorial : ℝ))
          (u^i/(i.factorial : ℝ)) u := by
      convert! (hasDerivAt_pow (i+1) u).div_const ((i+1).factorial : ℝ) using 1
      rw [Nat.factorial_succ,Nat.add_sub_cancel]
      push_cast; field_simp
    convert! (HasDerivAt.sum hh).add_const 1 using 1
    funext x
    simp [S,Finset.sum_range_succ']

lemma S_inc (n : ℕ) (u h : ℝ) (hu : 0 ≤ u) (hh : 0 ≤ h) :
    S n (u+h) ≤ S n u + h*S (n-1) u + h^2*Real.exp (u+h) := by
  rcases hh.eq_or_lt with h0|h0
  · simp [←h0]
  obtain ⟨v,⟨hv,hv'⟩,he⟩ := exists_hasDerivAt_eq_slope (S n) (S (n-1))
    (show u < u+h by linarith) (S_cont n).continuousOn (fun x _ => S_der _ _)
  obtain ⟨w,⟨hw,hw'⟩,hg⟩ := exists_hasDerivAt_eq_slope (S (n-1)) (S (n-1-1))
    hv (S_cont _).continuousOn (fun x _ => S_der _ _)
  rw [eq_div_iff (by linarith)] at he hg
  have hx : S (n-1-1) w ≤ Real.exp (u+h) :=
    (Real.sum_le_exp_of_nonneg (show 0 ≤ w by linarith) _).trans (Real.exp_le_exp.mpr (by linarith))
  have hi : S (n-1) v ≤ S (n-1) u + h*Real.exp (u+h) := by
    nlinarith only [hg,mul_le_mul hx (show v-u ≤ h by linarith) (by linarith) (Real.exp_pos _).le]
  nlinarith only [he,mul_le_mul_of_nonneg_left hi hh]

def Pois (n : ℕ) (x Z F : ℝ) := Real.exp (-(x*(Z+F)))*S n (x*F)
lemma Pois_pos (n : ℕ) {x Z F : ℝ} (hx : 0 ≤ x) (hZ : 0 ≤ Z) (hF : 0 ≤ F) :
    0 ≤ Pois n x Z F ∧ Pois n x Z F ≤ 1 := by
  have hm := mul_nonneg hx hF
  refine ⟨mul_nonneg (Real.exp_pos _).le (S_pos _ hm),?_⟩
  have hi := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hm n) (Real.exp_pos (-(x*(Z+F)))).le
  rw [←Real.exp_add] at hi
  exact hi.trans (Real.exp_le_one_iff.mpr (by nlinarith))

lemma Pois_add (n : ℕ) (x Z F z f : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hZ : 0 ≤ Z) (hF : 0 ≤ F) (hz : 0 ≤ z) (hf : 0 ≤ f) :
    Pois n x (z+Z) (f+F) ≤ (1-x*(z+f)*wt z)*Pois n x Z F +
      x*f*wt z*Pois (n-1) x Z F + 3*f*(z+f) := by
  have hxf := mul_nonneg hx.1 hf
  have hx' := mul_le_of_le_one_left hf hx.2
  have hinc := mul_le_mul_of_nonneg_left (S_inc n (x*F) (x*f) (mul_nonneg hx.1 hF) hxf)
    (Real.exp_pos (-(x*(z+Z+(f+F))))).le
  have e1 : Real.exp (-(x*(z+Z+(f+F)))) =
      Real.exp (-(x*(z+f)))*Real.exp (-(x*(Z+F))) := by rw [←Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(x*(z+Z+(f+F))))*Real.exp (x*F+x*f) ≤ 1 := by
    rw [←Real.exp_add]; apply Real.exp_le_one_iff.mpr; nlinarith [hx.1]
  have he : Pois n x (z+Z) (f+F) ≤ Real.exp (-(x*(z+f)))*Pois n x Z F +
      x*f*Real.exp (-(x*(z+f)))*Pois (n-1) x Z F + f^2 := by
    unfold Pois
    rw [show x*(f+F) = x*F+x*f by ring,e1]
    rw [e1] at hinc e2
    nlinarith only [hinc,mul_le_mul_of_nonneg_left e2 (sq_nonneg (x*f)),sq_le_sq₀ hxf hf |>.2 hx']
  have h1 := Pois_pos n hx.1 hZ hF
  have h2 := Pois_pos (n-1) hx.1 hZ hF
  have hw : Real.exp (-(x*(z+f))) ≤ wt z + z := by
    linarith [wt_lin z,Real.exp_le_one_iff.mpr (show -(x*(z+f)) ≤ 0 by nlinarith [hx.1])]
  nlinarith only [he,mul_le_mul_of_nonneg_right (entry x z f hx hz hf) h1.1,
    mul_le_mul_of_nonneg_left h1.2 (mul_nonneg hf (add_nonneg hz hf)),
    mul_le_mul_of_nonneg_right hw (mul_nonneg hxf h2.1),
    mul_le_mul_of_nonneg_left (mul_le_one₀ hx.2 h2.1 h2.2) (mul_nonneg hf hz),mul_nonneg hf hz]

lemma tiny (l : List Edge) (hl : Ok l) (d : ℝ) (hd : 0 ≤ d) (hsmall : ∀ e ∈ l, e.2 ≤ d)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    Pois n x (kill l) (mass l) ≤ U l n x + 3*d*(kill l+mass l) := by
  induction l generalizing n with
  | nil =>
    cases n with
    | zero => simp [U,Pois,S,kill,mass]
    | succ n => simp [U,Pois,S,kill,mass,Finset.sum_range_succ']
  | cons e l ih =>
    obtain ⟨he,hl⟩ := (ok_cons _ _).mp hl
    specialize ih hl (fun a ha => hsmall a (List.mem_cons_of_mem _ ha))
    obtain ⟨ha,hb⟩ := coef_pos he hx
    have hZ := kill_nonneg hl
    have hF := mass_nonneg hl
    rw [kill_cons,mass_cons,U]
    refine (Pois_add n x _ _ _ _ hx hZ hF he.1 he.2.1).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (ih n) ha
    have h2 := mul_le_mul_of_nonneg_left (ih (n-1)) hb
    have h3 := mul_le_mul_of_nonneg_right (hsmall e (by simp)) (add_nonneg he.1 he.2.1)
    unfold coef at *
    nlinarith only [h1,h2,h3,mul_nonneg (mul_nonneg (mul_nonneg hx.1 he.1) (wt_pos e.1).le)
      (mul_nonneg hd (add_nonneg hZ hF))]

def goal (k : ℕ) (Z F : ℝ) := ∫ x in (0:ℝ)..1, Pois (k+1) x Z F
def pot (l : List Edge) := (l.map (fun e => e.2^2)).sum
@[simp] lemma pot_cons (e : Edge) (l : List Edge) : pot (e::l) = e.2^2 + pot l := by
  simp [pot]
lemma pot_nonneg (l : List Edge) : 0 ≤ pot l := by
  induction l with
  | nil => simp [pot]
  | cons e l ih =>
    rw [pot_cons]; exact add_nonneg (sq_nonneg _) ih


lemma aux (k : ℕ) (hk : 2 ≤ k) (d : ℝ) (hd : 0 < d)
    (n : ℕ) (l : List Edge) (hl : Ok l) (hZ : kill l ≤ 1) (hF : mass l ≤ k)
    (hpot : pot l < n*(d^2/2)) :
    goal k (kill l) (mass l) ≤ val l k + 12*d*(kill l+mass l) := by
  induction n generalizing l with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hpot
    exact absurd hpot (not_lt.mpr (pot_nonneg l))
  | succ n ih =>
    by_cases h : ∀ e ∈ l, e.2 ≤ 4*d
    · have hi : goal k (kill l) (mass l) ≤
          ∫ x in (0:ℝ)..1, U l (k+1) x + 3*(4*d)*(kill l+mass l) :=
        intervalIntegral.integral_mono_on zero_le_one
          (Continuous.intervalIntegrable (by unfold Pois; fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (fun x hx => tiny l hl (4*d) (by positivity) h x hx (k+1))
      rw [intervalIntegral.integral_add,intervalIntegral.integral_const,sub_zero,one_smul] at hi
      · unfold val; linarith only [hi]
      all_goals apply Continuous.intervalIntegrable; fun_prop
    push Not at h
    obtain ⟨e,he,hh⟩ := h
    classical
    obtain ⟨⟨z,f⟩,hm,hmax⟩ := l.toFinset.exists_max_image q ⟨e,List.mem_toFinset.mpr he⟩
    have hmem := List.mem_toFinset.mp hm
    have hf : d < f := by
      linarith only [hh,(q_spec (hl e he)).2.2.2.1,hmax e (List.mem_toFinset.mpr he),
        (show q (z,f) ≤ 2*f from (q_spec (hl _ hmem)).2.2.2.2.1)]
    obtain ⟨l₁,l₂,hl12⟩ := List.mem_iff_append.mp hmem
    let r := l₁ ++ l₂
    have hperm : l.Perm ((z,f)::r) := hl12 ▸ List.perm_middle
    have hr : Ok r := fun a ha => hl a (hperm.mem_iff.mpr (List.mem_cons_of_mem _ ha))
    have hmax' : ∀ a ∈ r, q a ≤ q (z,f) := fun a ha => hmax a
      (List.mem_toFinset.mpr (hperm.mem_iff.mpr (List.mem_cons_of_mem _ ha)))
    obtain ⟨hz,_,hy⟩ := hl (z,f) hmem
    change 0 ≤ z at hz
    change z+f ≤ 1 at hy
    have hv : val l k = val ((z,f)::r) k :=
      intervalIntegral.integral_congr (fun x _ => perm hperm _ x)
    have hpm : mass l = f + mass r := (hperm.map Prod.snd).sum_eq.trans (mass_cons _ _)
    have hpk : kill l = z + kill r := (hperm.map Prod.fst).sum_eq.trans (kill_cons _ _)
    have hpp : pot l = f^2 + pot r :=
      (hperm.map (fun e : Edge => e.2^2)).sum_eq.trans (pot_cons _ _)
    push_cast at hpot
    have ht' : Valid (z/2,f/2) := ⟨by dsimp; linarith,by dsimp; linarith,by dsimp; linarith⟩
    let s := (z/2,f/2)::(z/2,f/2)::r
    have hs : kill s = kill l := by unfold s; simp only [kill_cons]; linarith
    have hs' : mass s = mass l := by unfold s; simp only [mass_cons]; linarith
    have hi := ih s (by simp only [s,ok_cons,ht',hr,and_self]) (hs.trans_le hZ) (hs'.trans_le hF)
      (by unfold s; simp only [pot_cons]; nlinarith)
    rw [hs,hs'] at hi
    exact hi.trans (add_le_add (show val s k ≤ val l k by
      rw [hv]; exact halves r hr k hk z f hz (by linarith) hy (by linarith) (by linarith) hmax') le_rfl)

lemma convert_mass (k : ℕ) (hk : 2 ≤ k) (l : List Edge) (hl : Ok l)
    (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ mass l) :
    ∃ s : List Edge, Ok s ∧ kill s = kill l + d ∧ mass s = mass l - d ∧
      ∀ a : List Edge, Ok a → val (a ++ s) k ≤ val (a ++ l) k := by
  induction l generalizing d with
  | nil =>
    simp [mass] at hd'
    refine ⟨[],hl,by linarith,by linarith,fun _ _ => le_rfl⟩
  | cons e l ih =>
    obtain ⟨he,hl⟩ := (ok_cons _ _).mp hl
    obtain ⟨hz,hf,hy⟩ := he
    let u := min d e.2
    have hu : 0 ≤ u := le_min hd hf
    have hu' : u ≤ e.2 := min_le_right _ _
    have hu'' : u ≤ d := min_le_left _ _
    rw [mass_cons] at hd'
    have hh : d-u ≤ mass l := by
      unfold u; rcases le_total d e.2 with h|h
      · rw [min_eq_left h,sub_self]; exact mass_nonneg hl
      · rw [min_eq_right h]; linarith
    obtain ⟨r,hr,hk',hm',hval⟩ := ih hl (d-u) (by linarith) hh
    let g : Edge := (e.1+u,e.2-u)
    have hg : Valid g := ⟨add_nonneg hz hu,sub_nonneg.mpr hu',by dsimp [g]; linarith⟩
    refine ⟨g::r, (ok_cons _ _).mpr ⟨hg,hr⟩,?_,?_,?_⟩
    · simp only [kill_cons,g]; linarith
    · simp only [mass_cons,g]; linarith
    intro a ha
    have ht := hval (a++[g]) (by
      intro b hb; rcases List.mem_append.mp hb with hb|hb
      · exact ha b hb
      · simpa [List.mem_singleton.mp hb] using hg)
    simp only [List.append_assoc,List.singleton_append] at ht
    refine ht.trans ?_
    have hv (e : Edge) : val (a++e::l) k = val (e::(a++l)) k :=
      intervalIntegral.integral_congr (fun x _ => perm List.perm_middle _ x)
    rw [hv,hv]
    exact turn _ (by
      intro b hb; exact (List.mem_append.mp hb).elim (ha b) (hl b))
      k hk e.1 e.2 hz hf hy u hu hu'

lemma integrated (k : ℕ) (hk : 2 ≤ k) (l : List Edge) (hl : Ok l)
    (d : ℝ) (hd : d = max 0 (mass l - k)) (hZ : kill l + d ≤ 1) :
    goal k (kill l+d) (mass l-d) ≤ val l k := by
  have hd0 : 0 ≤ d := by rw [hd]; exact le_max_left _ _
  have hd1 : d ≤ mass l := by rw [hd]; exact max_le (mass_nonneg hl) (by simp)
  obtain ⟨r,hr,hk',hm',hv⟩ := convert_mass k hk l hl d hd0 hd1
  rw [←hk',←hm']
  refine le_trans ?_ (by simpa using hv [] (by simp [Ok]) : val r k ≤ val l k)
  have h1 : kill r ≤ 1 := by linarith
  have h2 : mass r ≤ k := by linarith [le_max_right 0 (mass l - k)]
  by_contra! h
  let B := 1 + 12*(kill r + mass r)
  have hB : 0 < B := by unfold B; linarith [mass_nonneg hr, kill_nonneg hr]
  let ε := (goal k (kill r) (mass r)-val r k)/B
  have hε : 0 < ε := div_pos (sub_pos.mpr h) hB
  obtain ⟨n,hn⟩ := exists_nat_gt (pot r / (ε^2/2))
  have haux := aux k hk ε hε n r hr h1 h2 ((div_lt_iff₀ (by positivity)).mp hn)
  have heq : ε * B = goal k (kill r) (mass r) - val r k := div_mul_cancel₀ _ hB.ne'
  unfold B at heq
  linarith

/- Q and the finite-set recursion through Q_insert are from Shuze Chen,
Prove2Me reduction e3897bad-24e0-4152-9455-839a50d8e207 (Apache-2.0).
-/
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

omit [DecidableEq ι] in
lemma pairs_ok (p y : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (D : Finset ι) :
    Ok (D.toList.map (pair p y)) := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  exact pair_ok p y hp hy i

lemma pair_sums (p y : ι → ℝ) (D : Finset ι) :
    kill (D.toList.map (pair p y)) = ∑ i ∈ D, p i * y i ∧
    mass (D.toList.map (pair p y)) = ∑ i ∈ D, (1 - p i) * y i := by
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
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (D : Finset ι) (n : ℕ) :
    let α := fun i => x * y i * aT (p i*y i) * (1-p i)
    let β := fun i => 1 - x * y i * aT (p i*y i)
    let l := D.toList.map (pair p y)
    U l n x ≤ Q α β D n := by
  let α := fun i => x * y i * aT (p i*y i) * (1-p i)
  let β := fun i => 1 - x * y i * aT (p i*y i)
  induction D using Finset.induction_on generalizing n with
  | empty => simp [Q_empty,U]
  | insert i D hi ih =>
    let l := D.toList.map (pair p y)
    let e := pair p y i
    have h0 := pair_ok p y hp hy i
    have h1 := pairs_ok p y hp hy D
    have hh := perm ((Finset.toList_insert hi).map (pair p y)) n x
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
    have hβ0 : 0 ≤ β i := (coef_pos h0 hx).1.trans hβ
    dsimp only
    rw [hh,List.map_cons,Q_insert _ _ _ _ hi,U]
    change coef e x * U l n x + x*e.2*wt e.1*U l (n-1) x ≤
      β i * Q α β D n + α i * Q α β D (n-1)
    have hq (j : ℕ) : U l j x ≤ Q α β D j := ih j
    have hu : U l (n-1) x ≤ U l n x := (pos h1 n hx).2
    have hp' : 0 ≤ U l (n-1) x := (pos h1 _ hx).1
    linarith only [mul_le_mul_of_nonneg_right htot hp',
      mul_le_mul_of_nonneg_right hβ (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left (hq n) hβ0, mul_le_mul_of_nonneg_left (hq (n-1)) hα]

end ManyProbe

open ManyProbe
open OfflineStochMatch.Attenuation in
theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdmondsMatching65.Polyhedron.Graph V E) (p y : E → ℝ) (t : V → ℕ∞) (aT : ℝ → ℝ)
    (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1) (hy : ∀ f, 0 ≤ y f ∧ y f ≤ 1)
    (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2)) (e : E) (r : V)
    (n : ℕ) (hn : 2 ≤ n) (htn : t r = n) (m F δ : ℝ)
    (hm : m = ∑ f ∈ otherIncident G e r, p f * y f)
    (hF : F = ∑ f ∈ otherIncident G e r, (1 - p f) * y f)
    (hδ : δ = max 0 (F - ((n : ℝ) - 1))) (hbud : m + δ ≤ 1) :
    ∫ x in (0 : ℝ)..1, Real.exp (-(x * (m + δ))) *
        ∑ k ∈ Finset.range n,
          Real.exp (-(x * (F - δ))) * (x * (F - δ)) ^ k / (k.factorial : ℝ)
      ≤ ∫ x in (0 : ℝ)..1, sideProb G p t y aT e r x := by
  rcases eq_or_lt_of_le hn with rfl|hge
  · norm_num only [Nat.cast_ofNat] at hδ
    have hF0 : 0 ≤ F := by
      rw [hF]
      exact Finset.sum_nonneg fun f _ => mul_nonneg (sub_nonneg.mpr (hp f).2) (hy f).1
    have hd : 0 ≤ δ := hδ.symm ▸ le_max_left _ _
    have hL : 0 ≤ F-δ := by
      rw [hδ]; exact sub_nonneg.mpr (max_le hF0 (by linarith))
    have hL1 : F-δ ≤ 1 := by
      rw [hδ]; linarith [le_max_right 0 (F-1)]
    have ht : ∑ i ∈ otherIncident G e r, y i ≤ m + δ + (F-δ) := by
      have he : m + F = ∑ i ∈ otherIncident G e r, y i := by
        rw [hm,hF,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _; ring
      linarith
    have h := side_int_two (otherIncident G e r) p y hp hy aT haT (m+δ) (F-δ)
      hbud hL hL1 ht (by linarith)
    refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
    · apply intervalIntegral.integral_congr
      intro x _
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial_zero,
        Nat.factorial_one,pow_zero,pow_one,Nat.cast_one,div_one,zero_add,mul_one]
      rw [show -(x*(m+δ+(F-δ))) = -(x*(m+δ)) + -(x*(F-δ)) by ring,Real.exp_add]
      ring
    · apply intervalIntegral.integral_congr
      intro x _
      rw [sideProb_eq_sum,htn]
      unfold attProb
      apply Finset.sum_congr _ (fun _ _ => rfl)
      apply Finset.filter_congr
      intro A _
      constructor
      · intro hA
        exact_mod_cast (show A.card + 1 ≤ 2 by omega)
      · intro hA
        have : A.card + 1 ≤ 2 := by exact_mod_cast hA
        omega
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hk : 2 ≤ k := by omega
    let D := otherIncident G e r
    let l := D.toList.map (pair p y)
    have h1 : kill l = m := (pair_sums p y D).1.trans hm.symm
    have h2 : mass l = F := (pair_sums p y D).2.trans hF.symm
    have hd : δ = max 0 (mass l - k) := by rw [h2,hδ]; push_cast; ring_nf
    have hi := integrated k hk l (pairs_ok p y hp hy D) δ hd (by rw [h1]; exact hbud)
    rw [h1,h2] at hi
    refine le_trans (le_of_eq ?_) (hi.trans ?_)
    · unfold goal Pois S
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [show -(x*(m+δ+(F-δ))) = -(x*(m+δ)) + -(x*(F-δ)) by ring,Real.exp_add]
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    · have he : (∫ x in (0:ℝ)..1, sideProb G p t y aT e r x) =
          ∫ x in (0:ℝ)..1, Q (fun i => x*y i*aT (p i*y i)*(1-p i))
            (fun i => 1-x*y i*aT (p i*y i)) D (k+1) := by
        apply intervalIntegral.integral_congr
        intro x _
        rw [sideProb_eq_sum,htn]
        unfold attProb Q
        apply Finset.sum_congr _ (fun _ _ => rfl)
        apply Finset.filter_congr
        intro A _
        constructor
        · intro hA
          have : A.card + 1 ≤ k+1 := by exact_mod_cast hA
          omega
        · intro hA
          exact_mod_cast (show A.card + 1 ≤ k+1 by omega)
      rw [he]
      unfold val Q
      apply intervalIntegral.integral_mono_on zero_le_one
      · apply Continuous.intervalIntegrable; fun_prop
      · apply Continuous.intervalIntegrable; fun_prop
      intro x hx
      exact pair_lower p y hp hy aT haT x hx D (k+1)
