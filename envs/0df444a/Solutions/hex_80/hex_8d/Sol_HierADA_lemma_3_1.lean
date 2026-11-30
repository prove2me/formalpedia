-- Prove2me | solution 1 for HierADA.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:02:37.158026+00:00
-- url     : https://prove2.me/submissions/b763ba61-3769-4f5e-95ac-6f866579f858

import Mathlib
import Definitions.hex_f3.hex_66.Def_IsRandomnessNecessaryADA_Plain_Protocol
import Definitions.hex_8b.hex_ca.Def_ContinualCounting_IsApproxDP
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy
import Definitions.hex_b7.hex_61.Def_NondualOpt_cappedSimplex
import Definitions.hex_8b.hex_54.Def_HierADA_penalty

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset

namespace L31

variable {U : Type} [Fintype U] [DecidableEq U] {r : ℕ}

/-- prefix of length `i` (coordinates `< i`). -/
def pre (i : ℕ) (s : Fin r → U) : Fin r → Option U := fun j => if j.val < i then some (s j) else none

lemma pre_update (i : Fin r) (s : Fin r → U) (x : U) : pre i.val (Function.update s i x) = pre i.val s := by
  funext j
  unfold pre
  split_ifs with h
  · rw [Function.update_of_ne]
    intro hj; subst hj; exact lt_irrefl _ h
  · rfl

lemma pre_mono {n : ℕ} {s s' : Fin r → U} (h : pre n s = pre n s') {i : ℕ} (hi : i ≤ n) :
    pre i s = pre i s' := by
  funext j
  have := congrFun h j
  unfold pre at *
  by_cases hj : j.val < i
  · have hj' : j.val < n := lt_of_lt_of_le hj hi
    simp only [hj, hj', if_true] at this ⊢
    exact this
  · simp [hj]

lemma pre_coord {n : ℕ} {s s' : Fin r → U} (h : pre n s = pre n s') (i : Fin r) (hi : i.val < n) :
    s i = s' i := by
  have := congrFun h i
  unfold pre at this
  simp only [hi, if_true, Option.some.injEq] at this
  exact this

variable (w : (Fin r → U) → ℝ)

/-- mass of the prefix class of `s`. -/
noncomputable def mass (i : ℕ) (s : Fin r → U) : ℝ := ∑ s', if pre i s' = pre i s then w s' else 0

/-- conditional expectation (unnormalized numerator) of `φ` on the prefix class. -/
noncomputable def cnum (i : ℕ) (φ : (Fin r → U) → ℝ) (s : Fin r → U) : ℝ :=
  ∑ s', if pre i s' = pre i s then w s' * φ s' else 0

lemma mass_congr (i : ℕ) {s s' : Fin r → U} (h : pre i s = pre i s') : mass w i s = mass w i s' := by
  unfold mass; rw [h]

lemma cnum_congr (i : ℕ) (φ : (Fin r → U) → ℝ) {s s' : Fin r → U} (h : pre i s = pre i s') :
    cnum w i φ s = cnum w i φ s' := by
  unfold cnum; rw [h]

lemma le_mass (hw : ∀ s, 0 ≤ w s) (i : ℕ) (s : Fin r → U) : w s ≤ mass w i s := by
  unfold mass
  have : w s = if pre i s = pre i s then w s else 0 := by simp
  rw [this]
  exact Finset.single_le_sum (f := fun s' => if pre i s' = pre i s then w s' else 0)
    (fun s' _ => by split_ifs <;> simp [hw]) (Finset.mem_univ s)

lemma mass_nonneg (hw : ∀ s, 0 ≤ w s) (i : ℕ) (s : Fin r → U) : 0 ≤ mass w i s :=
  le_trans (hw s) (le_mass w hw i s)

/-- **Tower property.** -/
lemma tower (hw : ∀ s, 0 ≤ w s) (i : ℕ) (g φ : (Fin r → U) → ℝ)
    (hg : ∀ s s', pre i s = pre i s' → g s = g s') :
    ∑ s, w s * g s * (cnum w i φ s / mass w i s) = ∑ s, w s * g s * φ s := by
  have step1 : ∑ s, w s * g s * (cnum w i φ s / mass w i s) =
      ∑ s, ∑ s', (if pre i s' = pre i s then w s * g s / mass w i s * (w s' * φ s') else 0) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold cnum
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    split_ifs <;> ring
  rw [step1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  have key : ∀ s, (if pre i s' = pre i s then w s * g s / mass w i s * (w s' * φ s') else 0) =
      (if pre i s = pre i s' then w s else 0) * (g s' / mass w i s' * (w s' * φ s')) := by
    intro s
    by_cases h : pre i s = pre i s'
    · rw [if_pos h.symm, if_pos h, hg s s' h, mass_congr w i h]; ring
    · rw [if_neg (Ne.symm h), if_neg h]; ring
  rw [Finset.sum_congr rfl fun s _ => key s, ← Finset.sum_mul]
  change mass w i s' * _ = _
  by_cases hm : mass w i s' = 0
  · have : w s' = 0 := le_antisymm (hm ▸ le_mass w hw i s') (hw s')
    simp [this]
  · field_simp

end L31

namespace L31

variable {U : Type} [Fintype U] [DecidableEq U] {r : ℕ}
variable (w : (Fin r → U) → ℝ)

/-- conditional law of coordinate `i` given the prefix `< i`. -/
noncomputable def cp (i : Fin r) (s : Fin r → U) (x : U) : ℝ :=
  cnum w i.val (fun s' => if s' i = x then 1 else 0) s / mass w i.val s

lemma cp_congr (i : Fin r) {s s' : Fin r → U} (h : pre i.val s = pre i.val s') (x : U) :
    cp w i s x = cp w i s' x := by
  unfold cp; rw [cnum_congr w _ _ h, mass_congr w _ h]

lemma cp_nonneg (hw : ∀ s, 0 ≤ w s) (i : Fin r) (s : Fin r → U) (x : U) : 0 ≤ cp w i s x := by
  unfold cp cnum
  apply div_nonneg
  · refine Finset.sum_nonneg fun s' _ => ?_
    by_cases h : pre i.val s' = pre i.val s
    · rw [if_pos h]; exact mul_nonneg (hw _) (by dsimp only; split_ifs <;> norm_num)
    · rw [if_neg h]
  · exact mass_nonneg w hw _ _

lemma sum_cp_le (hw : ∀ s, 0 ≤ w s) (i : Fin r) (s : Fin r → U) : ∑ x, cp w i s x ≤ 1 := by
  unfold cp
  rw [← Finset.sum_div]
  have : ∑ x, cnum w i.val (fun s' => if s' i = x then 1 else 0) s = mass w i.val s := by
    unfold cnum mass
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ => ?_
    split_ifs
    · simp
    · simp
  rw [this]
  exact div_self_le_one _

/-- Tower property for functions of the `i`-th coordinate. -/
lemma tower2 (hw : ∀ s, 0 ≤ w s) (i : Fin r) (g : (Fin r → U) → ℝ) (Φ : (Fin r → U) → U → ℝ)
    (hg : ∀ s s', pre i.val s = pre i.val s' → g s = g s')
    (hΦ : ∀ x s s', pre i.val s = pre i.val s' → Φ s x = Φ s' x) :
    ∑ s, w s * g s * Φ s (s i) = ∑ s, w s * g s * ∑ x, cp w i s x * Φ s x := by
  have h1 : ∀ s, w s * g s * Φ s (s i) =
      ∑ x, w s * (g s * Φ s x) * (if s i = x then 1 else 0) := by
    intro s
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; simp [mul_assoc]
  rw [Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_comm]
  have h2 : ∀ x, ∑ s, w s * (g s * Φ s x) * (if s i = x then 1 else 0) =
      ∑ s, w s * (g s * Φ s x) * (cnum w i.val (fun s' => if s' i = x then 1 else 0) s /
        mass w i.val s) := by
    intro x
    rw [tower w hw i.val (fun s => g s * Φ s x) _ fun s s' h => by rw [hg s s' h, hΦ x s s' h]]
  rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold cp; ring

end L31

namespace L31

lemma var_le {ι : Type} (S : Finset ι) (p a : ι → ℝ) (B : ℝ) (hp : ∀ x ∈ S, 0 ≤ p x)
    (hps : ∑ x ∈ S, p x ≤ 1) (ha : ∀ x ∈ S, 0 ≤ a x ∧ a x ≤ B) :
    ∑ x ∈ S, p x * (a x - ∑ y ∈ S, p y * a y) ^ 2 ≤ B ^ 2 / 4 := by
  set c := ∑ y ∈ S, p y * a y with hc
  clear_value c
  have e1 : ∑ x ∈ S, p x * (a x - c) ^ 2 =
      ∑ x ∈ S, p x * a x ^ 2 - 2 * c * c + c ^ 2 * ∑ x ∈ S, p x := by
    calc ∑ x ∈ S, p x * (a x - c) ^ 2
        = ∑ x ∈ S, (p x * a x ^ 2 - 2 * c * (p x * a x) + c ^ 2 * p x) :=
          Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x ∈ S, p x * a x ^ 2 - 2 * c * ∑ x ∈ S, p x * a x + c ^ 2 * ∑ x ∈ S, p x := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [← hc]
  have e2 : ∑ x ∈ S, p x * a x ^ 2 ≤ B * c := by
    rw [hc, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have h := ha x hx
    have hp' := hp x hx
    calc p x * a x ^ 2 = (p x * a x) * a x := by ring
      _ ≤ (p x * a x) * B := mul_le_mul_of_nonneg_left h.2 (mul_nonneg hp' h.1)
      _ = B * (p x * a x) := by ring
  have e3 : c ^ 2 * ∑ x ∈ S, p x ≤ c ^ 2 := by
    have := sq_nonneg c
    nlinarith
  rw [e1]
  nlinarith [sq_nonneg (B / 2 - c)]

lemma exp_le_quad (x : ℝ) (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le hx
  have := (abs_le.mp this).2
  linarith

variable {U : Type} [Fintype U] [DecidableEq U] {r : ℕ}
variable (w : (Fin r → U) → ℝ) (D : U → ℝ) (ε : ℝ) (y : U → ℝ)

noncomputable def clipv (p d : ℝ) : ℝ := max (Real.exp (-ε)) (min (Real.exp ε) (d / p))

lemma clipv_ge (p d : ℝ) : Real.exp (-ε) ≤ clipv ε p d := le_max_left _ _

lemma clipv_le (hε : 0 ≤ ε) (p d : ℝ) : clipv ε p d ≤ Real.exp ε := by
  unfold clipv
  apply max_le
  · exact Real.exp_le_exp.mpr (by linarith)
  · exact min_le_left _ _

noncomputable def vv (i : Fin r) (s : Fin r → U) (x : U) : ℝ := clipv ε (cp w i s x) (D x)

noncomputable def cc (i : Fin r) (s : Fin r → U) : ℝ := ∑ x, cp w i s x * (vv w D ε i s x * y x)

noncomputable def Z (i : Fin r) (s : Fin r → U) : ℝ :=
  vv w D ε i s (s i) * y (s i) - cc w D ε y i s

noncomputable def Sn (n : ℕ) (s : Fin r → U) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < n), Z w D ε y i s

lemma vv_congr (i : Fin r) {s s' : Fin r → U} (h : pre i.val s = pre i.val s') (x : U) :
    vv w D ε i s x = vv w D ε i s' x := by
  unfold vv; rw [cp_congr w i h]

lemma cc_congr (i : Fin r) {s s' : Fin r → U} (h : pre i.val s = pre i.val s') :
    cc w D ε y i s = cc w D ε y i s' := by
  unfold cc
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cp_congr w i h, vv_congr w D ε i h]

lemma Z_congr (i : Fin r) {s s' : Fin r → U} (h : pre i.val s = pre i.val s') (hi : s i = s' i) :
    Z w D ε y i s = Z w D ε y i s' := by
  unfold Z; rw [hi, vv_congr w D ε i h, cc_congr w D ε y i h]

lemma Sn_congr (n : ℕ) {s s' : Fin r → U} (h : pre n s = pre n s') :
    Sn w D ε y n s = Sn w D ε y n s' := by
  unfold Sn
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i.val < n := (Finset.mem_filter.mp hi).2
  exact Z_congr w D ε y i (pre_mono h hi'.le) (pre_coord h i hi')

lemma filter_succ (n : ℕ) (h : n < r) :
    Finset.univ.filter (fun i : Fin r => i.val < n + 1) =
      insert ⟨n, h⟩ (Finset.univ.filter (fun i : Fin r => i.val < n)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
    · exact Or.inr h1
    · exact Or.inl (Fin.ext h1)
  · rintro (h1 | h1)
    · rw [h1]; exact Nat.lt_succ_self n
    · omega

section bounds
variable (hw : ∀ s, 0 ≤ w s) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hy : ∀ x, 0 ≤ y x ∧ y x ≤ 1)
include hw hε0 hε1 hy

lemma a_mem (i : Fin r) (s : Fin r → U) (x : U) :
    0 ≤ vv w D ε i s x * y x ∧ vv w D ε i s x * y x ≤ Real.exp 1 := by
  have h1 : 0 ≤ vv w D ε i s x := le_trans (Real.exp_pos _).le (clipv_ge ε _ _)
  have h2 : vv w D ε i s x ≤ Real.exp 1 :=
    le_trans (clipv_le ε hε0 _ _) (Real.exp_le_exp.mpr hε1)
  obtain ⟨hy0, hy1⟩ := hy x
  constructor
  · exact mul_nonneg h1 hy0
  · nlinarith

lemma cc_mem (i : Fin r) (s : Fin r → U) :
    0 ≤ cc w D ε y i s ∧ cc w D ε y i s ≤ Real.exp 1 := by
  unfold cc
  constructor
  · exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (cp_nonneg w hw i s x) (a_mem w D ε y hw hε0 hε1 hy i s x).1
  · calc ∑ x, cp w i s x * (vv w D ε i s x * y x) ≤ ∑ x, cp w i s x * Real.exp 1 :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (a_mem w D ε y hw hε0 hε1 hy i s x).2 (cp_nonneg w hw i s x)
      _ = (∑ x, cp w i s x) * Real.exp 1 := by rw [Finset.sum_mul]
      _ ≤ 1 * Real.exp 1 :=
          mul_le_mul_of_nonneg_right (sum_cp_le w hw i s) (Real.exp_pos _).le
      _ = Real.exp 1 := one_mul _

lemma Z_abs (i : Fin r) (s : Fin r → U) : |Z w D ε y i s| ≤ Real.exp 1 := by
  unfold Z
  have := a_mem w D ε y hw hε0 hε1 hy i s (s i)
  have := cc_mem w D ε y hw hε0 hε1 hy i s
  rw [abs_le]; constructor <;> linarith

/-- Conditional MGF bound for one martingale difference. -/
lemma cond_mgf (i : Fin r) (g : (Fin r → U) → ℝ) (hg0 : ∀ s, 0 ≤ g s)
    (hg : ∀ s s', pre i.val s = pre i.val s' → g s = g s') (l : ℝ) (hl : |l| * Real.exp 1 ≤ 1) :
    ∑ s, w s * g s * Real.exp (l * Z w D ε y i s) ≤
      (1 + l ^ 2 * Real.exp 1 ^ 2 / 4) * ∑ s, w s * g s := by
  have hpt : ∀ s, w s * g s * Real.exp (l * Z w D ε y i s) ≤
      w s * g s * 1 + l * (w s * g s * Z w D ε y i s) + l ^ 2 * (w s * g s * Z w D ε y i s ^ 2) := by
    intro s
    have hx : |l * Z w D ε y i s| ≤ 1 := by
      rw [abs_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (Z_abs w D ε y hw hε0 hε1 hy i s) (abs_nonneg _)) hl
    have := exp_le_quad _ hx
    have hwg : 0 ≤ w s * g s := mul_nonneg (hw s) (hg0 s)
    have := mul_le_mul_of_nonneg_left this hwg
    nlinarith
  -- tower identities
  have hΦ1 : ∀ x s s', pre i.val s = pre i.val s' →
      vv w D ε i s x * y x = vv w D ε i s' x * y x := by
    intro x s s' h; rw [vv_congr w D ε i h]
  have t1 := tower2 w hw i g (fun s x => vv w D ε i s x * y x) hg hΦ1
  have hmean : ∑ s, w s * g s * Z w D ε y i s = 0 := by
    have : ∀ s, w s * g s * Z w D ε y i s =
        w s * g s * (vv w D ε i s (s i) * y (s i)) - w s * g s * cc w D ε y i s := by
      intro s; unfold Z; ring
    rw [Finset.sum_congr rfl fun s _ => this s, Finset.sum_sub_distrib, t1]
    simp [cc]
  have hΦ2 : ∀ x s s', pre i.val s = pre i.val s' →
      (vv w D ε i s x * y x - cc w D ε y i s) ^ 2 = (vv w D ε i s' x * y x - cc w D ε y i s') ^ 2 := by
    intro x s s' h; rw [vv_congr w D ε i h, cc_congr w D ε y i h]
  have t2 := tower2 w hw i g (fun s x => (vv w D ε i s x * y x - cc w D ε y i s) ^ 2) hg hΦ2
  have hvar : ∑ s, w s * g s * Z w D ε y i s ^ 2 ≤ Real.exp 1 ^ 2 / 4 * ∑ s, w s * g s := by
    have : ∑ s, w s * g s * Z w D ε y i s ^ 2 =
        ∑ s, w s * g s * ∑ x, cp w i s x * (vv w D ε i s x * y x - cc w D ε y i s) ^ 2 := by
      rw [← t2]; rfl
    rw [this, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hwg : 0 ≤ w s * g s := mul_nonneg (hw s) (hg0 s)
    have hv := var_le Finset.univ (cp w i s) (fun x => vv w D ε i s x * y x) (Real.exp 1)
      (fun x _ => cp_nonneg w hw i s x) (sum_cp_le w hw i s)
      (fun x _ => a_mem w D ε y hw hε0 hε1 hy i s x)
    have : cc w D ε y i s = ∑ x, cp w i s x * (vv w D ε i s x * y x) := rfl
    rw [this]
    nlinarith
  calc ∑ s, w s * g s * Real.exp (l * Z w D ε y i s)
      ≤ ∑ s, (w s * g s * 1 + l * (w s * g s * Z w D ε y i s) +
          l ^ 2 * (w s * g s * Z w D ε y i s ^ 2)) := Finset.sum_le_sum fun s _ => hpt s
    _ = ∑ s, w s * g s + l * ∑ s, w s * g s * Z w D ε y i s +
          l ^ 2 * ∑ s, w s * g s * Z w D ε y i s ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        simp
    _ ≤ (1 + l ^ 2 * Real.exp 1 ^ 2 / 4) * ∑ s, w s * g s := by
        rw [hmean]
        have := sq_nonneg l
        nlinarith

/-- Iterated MGF bound. -/
lemma mgf_iter (l : ℝ) (hl : |l| * Real.exp 1 ≤ 1) (n : ℕ) :
    ∑ s, w s * Real.exp (l * Sn w D ε y n s) ≤
      (1 + l ^ 2 * Real.exp 1 ^ 2 / 4) ^ n * ∑ s, w s := by
  have hq : 1 ≤ 1 + l ^ 2 * Real.exp 1 ^ 2 / 4 := by
    have := sq_nonneg (l * Real.exp 1); nlinarith
  have hW : 0 ≤ ∑ s, w s := Finset.sum_nonneg fun s _ => hw s
  induction n with
  | zero =>
    simp [Sn]
  | succ n ih =>
    by_cases h : n < r
    · have hS : ∀ s, Sn w D ε y (n + 1) s = Sn w D ε y n s + Z w D ε y ⟨n, h⟩ s := by
        intro s
        unfold Sn
        rw [filter_succ n h, Finset.sum_insert]
        · ring
        · simp
      have := cond_mgf w D ε y hw hε0 hε1 hy ⟨n, h⟩ (fun s => Real.exp (l * Sn w D ε y n s))
        (fun s => (Real.exp_pos _).le) (fun s s' hss =>
          congrArg (fun t => Real.exp (l * t)) (Sn_congr w D ε y n hss)) l hl
      calc ∑ s, w s * Real.exp (l * Sn w D ε y (n + 1) s)
          = ∑ s, w s * Real.exp (l * Sn w D ε y n s) * Real.exp (l * Z w D ε y ⟨n, h⟩ s) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [hS, mul_add, Real.exp_add]; ring
        _ ≤ (1 + l ^ 2 * Real.exp 1 ^ 2 / 4) * ∑ s, w s * Real.exp (l * Sn w D ε y n s) := this
        _ ≤ (1 + l ^ 2 * Real.exp 1 ^ 2 / 4) * ((1 + l ^ 2 * Real.exp 1 ^ 2 / 4) ^ n * ∑ s, w s) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = _ := by ring
    · have hS : ∀ s, Sn w D ε y (n + 1) s = Sn w D ε y n s := by
        intro s
        unfold Sn
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      simp only [hS]
      refine le_trans ih ?_
      have h0 : 0 ≤ (1 + l ^ 2 * Real.exp 1 ^ 2 / 4) ^ n := by positivity
      have h1 := mul_nonneg h0 hW
      have h2 : (1 + l ^ 2 * Real.exp 1 ^ 2 / 4) ^ (n + 1) * ∑ s, w s =
          (1 + l ^ 2 * Real.exp 1 ^ 2 / 4) * ((1 + l ^ 2 * Real.exp 1 ^ 2 / 4) ^ n * ∑ s, w s) := by
        ring
      rw [h2]
      nlinarith

end bounds

end L31

namespace L31

lemma clip_err (ε p d : ℝ) (hε : 0 ≤ ε) (hp : 0 ≤ p) (hd : 0 ≤ d) :
    |p * clipv ε p d - d| ≤ max (p - Real.exp ε * d) 0 + max (d - Real.exp ε * p) 0 := by
  have he1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have he2 : Real.exp (-ε) * Real.exp ε = 1 := by rw [← Real.exp_add]; simp
  have he3 : 0 < Real.exp (-ε) := Real.exp_pos _
  have hm1 : 0 ≤ max (p - Real.exp ε * d) 0 := le_max_right _ _
  have hm2 : 0 ≤ max (d - Real.exp ε * p) 0 := le_max_right _ _
  have hle : Real.exp (-ε) ≤ Real.exp ε := Real.exp_le_exp.mpr (by linarith)
  unfold clipv
  rcases eq_or_lt_of_le hp with h0 | hpos
  · rw [← h0]
    simp only [zero_mul, zero_sub, abs_neg, abs_of_nonneg hd]
    have : d ≤ max (d - Real.exp ε * 0) 0 := by simp [hd]
    have : 0 ≤ max (-(Real.exp ε * d)) 0 := le_max_right _ _
    linarith
  · set q := d / p with hq
    have hdq : d = p * q := by rw [hq]; field_simp
    rcases le_total q (Real.exp ε) with h1 | h1
    · rw [min_eq_right h1]
      rcases le_total (Real.exp (-ε)) q with h2 | h2
      · rw [max_eq_right h2, ← hdq]
        simp only [sub_self, abs_zero]
        linarith
      · rw [max_eq_left h2]
        have h3 : 0 ≤ p * Real.exp (-ε) - d := by
          rw [hdq]; nlinarith
        rw [abs_of_nonneg h3]
        have key : (Real.exp ε - 1) * q ≤ (Real.exp ε - 1) * Real.exp (-ε) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
        have h4 : p * Real.exp (-ε) - d ≤ p - Real.exp ε * d := by
          rw [hdq]; nlinarith [mul_le_mul_of_nonneg_left key hp]
        have := le_max_left (p - Real.exp ε * d) 0
        linarith
    · rw [min_eq_left h1, max_eq_right hle]
      have h3 : p * Real.exp ε - d ≤ 0 := by rw [hdq]; nlinarith
      rw [abs_of_nonpos h3]
      have := le_max_left (d - Real.exp ε * p) 0
      linarith

lemma sinh_bound (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Real.exp ε - Real.exp (-ε) ≤ 5 / 2 * ε := by
  have h1 := Real.exp_bound (x := ε) (by rw [abs_of_nonneg hε0]; exact hε1) (n := 3) (by norm_num)
  have h2 := Real.exp_bound (x := -ε) (by rw [abs_neg, abs_of_nonneg hε0]; exact hε1) (n := 3)
    (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg,
    abs_of_nonneg hε0] at h1 h2
  norm_num at h1 h2
  have h3 : ε ^ 3 ≤ ε := by
    have : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have a1 := (abs_le.mp h1).2
  have a2 := (abs_le.mp h2).1
  nlinarith

lemma det_finish (r k : ℕ) (hr : 1 ≤ r) (ε α : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hα0 : 0 < α)
    (hα1 : α < 1) (v : Fin r → ℝ) (hv : ∀ i, Real.exp (-ε) ≤ v i ∧ v i ≤ Real.exp ε)
    (hsum : |∑ i, v i - r| ≤ r * α / 4)
    (Y : Fin k → Fin r → ℝ) (μ : Fin k → ℝ) (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1)
    (hacc : ∀ t, |∑ i, v i * Y t i - r * μ t| ≤ r * α / 4) :
    ∃ u ∈ NondualOpt.cappedSimplex r 8, HierADA.penalty r u ≤ ε ^ 2 ∧
      ∀ t, |∑ i, u i * Y t i - μ t| ≤ α := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  set V := ∑ i, v i with hVdef
  have hs := abs_le.mp hsum
  have hV1 : r * (1 - α / 4) ≤ V := by nlinarith
  have hVpos : 0 < V := by nlinarith
  have he : Real.exp ε ≤ Real.exp 1 := Real.exp_le_exp.mpr hε1
  have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have hv0 : ∀ i, 0 ≤ v i := fun i => le_trans (Real.exp_pos _).le (hv i).1
  refine ⟨fun i => v i / V, ⟨fun i => ⟨div_nonneg (hv0 i) hVpos.le, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [div_le_div_iff₀ hVpos hrpos]
    have := (hv i).2
    nlinarith
  · rw [← Finset.sum_div, div_self hVpos.ne']
  · -- penalty
    set a := Real.exp ε
    set b := Real.exp (-ε)
    have hab : a * b = 1 := by
      simp only [a, b]; rw [← Real.exp_add]; simp
    have hsq : ∀ i, v i ^ 2 ≤ (a + b) * v i - 1 := by
      intro i
      have := (hv i).1; have := (hv i).2
      nlinarith
    set X := ∑ i, v i ^ 2 with hX
    have hXle : X ≤ (a + b) * V - r := by
      calc X ≤ ∑ i, ((a + b) * v i - 1) := Finset.sum_le_sum fun i _ => hsq i
        _ = (a + b) * V - r := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [hVdef]
    have hpen : HierADA.penalty r (fun i => v i / V) = (r * X - V ^ 2) / (2 * V ^ 2) := by
      unfold HierADA.penalty
      have e1 : ∀ i, (v i / V - 1 / (r : ℝ)) ^ 2 =
          v i ^ 2 / V ^ 2 - 2 / (r * V) * v i + 1 / (r : ℝ) ^ 2 := by
        intro i; field_simp; ring
      rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_div, ← Finset.mul_sum, ← hX, ← hVdef]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    rw [hpen, div_le_iff₀ (by positivity)]
    have hsb := sinh_bound ε hε0 hε1
    have hab0 : 0 ≤ a - b := by
      have : b ≤ a := Real.exp_le_exp.mpr (by linarith)
      linarith
    have k1 : r * X - V ^ 2 ≤ ((a - b) ^ 2 / 4) * V ^ 2 := by
      have := sq_nonneg ((a + b) / 2 * V - r)
      nlinarith
    have k2 : (a - b) ^ 2 ≤ (5 / 2 * ε) ^ 2 := pow_le_pow_left₀ hab0 hsb 2
    nlinarith [sq_nonneg V]
  · intro t
    set A := ∑ i, v i * Y t i
    have e : ∑ i, v i / V * Y t i = A / V := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, show A / V - μ t = (A - μ t * V) / V by field_simp, abs_div, abs_of_pos hVpos,
      div_le_iff₀ hVpos]
    have ha := abs_le.mp (hacc t)
    have hm := hμ t
    rw [abs_le]
    constructor <;> nlinarith

end L31

namespace L31
section prob
variable {U 𝒯 : Type} [Fintype U] [DecidableEq U] [Fintype 𝒯] {r : ℕ}
variable (D : PMF U) (M : (Fin r → U) → PMF 𝒯)

noncomputable def Dr (x : U) : ℝ := (D x).toReal
noncomputable def io (s : Fin r → U) : ℝ := ∏ j, Dr D (s j)
noncomputable def mm (s : Fin r → U) (T : 𝒯) : ℝ := (M s T).toReal
noncomputable def wT (T : 𝒯) (s : Fin r → U) : ℝ := io D s * mm M s T

lemma Dr_nonneg (x : U) : 0 ≤ Dr D x := ENNReal.toReal_nonneg

lemma sum_pmf_real {α : Type} [Fintype α] (p : PMF α) : ∑ x, (p x).toReal = 1 := by
  have h := PMF.tsum_coe p
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top p x), h]
  simp

lemma sum_Dr : ∑ x, Dr D x = 1 := sum_pmf_real D

lemma io_nonneg (s : Fin r → U) : 0 ≤ io D s := Finset.prod_nonneg fun j _ => Dr_nonneg D _

lemma sum_io : ∑ s : Fin r → U, io D s = 1 := by
  unfold io
  have := Fintype.prod_sum (fun (_ : Fin r) (x : U) => Dr D x)
  rw [← this, sum_Dr]
  simp

lemma mm_nonneg (s : Fin r → U) (T : 𝒯) : 0 ≤ mm M s T := ENNReal.toReal_nonneg

lemma sum_mm (s : Fin r → U) : ∑ T, mm M s T = 1 := sum_pmf_real (M s)

lemma wT_nonneg (T : 𝒯) (s : Fin r → U) : 0 ≤ wT D M T s :=
  mul_nonneg (io_nonneg D s) (mm_nonneg M s T)

lemma sum_wT : ∑ T, ∑ s, wT D M T s = 1 := by
  unfold wT
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_mm, mul_one]
  exact sum_io D

lemma io_update (i : Fin r) (s : Fin r → U) (x : U) :
    io D (Function.update s i x) * Dr D (s i) = io D s * Dr D x := by
  unfold io
  rw [← Finset.mul_prod_erase Finset.univ (fun j => Dr D (Function.update s i x j))
      (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => Dr D (s j)) (Finset.mem_univ i)]
  simp only [Function.update_self]
  have : ∏ j ∈ Finset.univ.erase i, Dr D (Function.update s i x j) =
      ∏ j ∈ Finset.univ.erase i, Dr D (s j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this]; ring

/-- The involution `(s, x) ↦ (s[i ↦ x], s_i)` preserves the weight `iid(s) D(x)`. -/
lemma swap (i : Fin r) (F : (Fin r → U) → U → ℝ) :
    ∑ s, io D s * ∑ x, Dr D x * F s x =
      ∑ s, io D s * ∑ x, Dr D x * F (Function.update s i x) (s i) := by
  have hinv : Function.Involutive
      (fun p : (Fin r → U) × U => (Function.update p.1 i p.2, p.1 i)) := by
    intro p
    simp [Function.update_idem, Function.update_eq_self]
  have h1 : ∀ G : (Fin r → U) → U → ℝ, ∑ s, io D s * ∑ x, Dr D x * G s x =
      ∑ p : (Fin r → U) × U, io D p.1 * Dr D p.2 * G p.1 p.2 := by
    intro G
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h1]
  refine Fintype.sum_equiv (hinv.toPerm _) _ _ fun p => ?_
  simp only [Function.Involutive.coe_toPerm, Function.update_self, Function.update_idem,
    Function.update_eq_self]
  rw [io_update]

variable [MeasurableSpace 𝒯] [MeasurableSingletonClass 𝒯]

lemma dp_real {ε δ : ℝ}
    (hM : ContinualCounting.IsApproxDP PrivLearn.Generic.Neighbors (fun s => (M s).toMeasure) ε δ)
    (hε0 : 0 ≤ ε) (hδ0 : 0 ≤ δ) (s s' : Fin r → U) (i : Fin r) (hss : ∀ j, j ≠ i → s j = s' j)
    (H : 𝒯 → ℝ) (hH : ∀ T, H T = 0 ∨ H T = 1) :
    ∑ T, mm M s T * H T ≤ Real.exp ε * ∑ T, mm M s' T * H T + δ := by
  classical
  have conv : ∀ s0, ∑ T, mm M s0 T * H T =
      ∑ T ∈ Finset.univ.filter (fun T => H T = 1), mm M s0 T := by
    intro s0
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    rcases hH T with h | h <;> simp [h]
  rw [conv, conv]
  set A := Finset.univ.filter (fun T => H T = 1)
  by_cases hi : s i = s' i
  · have : s = s' := funext fun j => by
      by_cases hj : j = i
      · subst hj; exact hi
      · exact hss j hj
    subst this
    have h0 : 0 ≤ ∑ T ∈ A, mm M s T := Finset.sum_nonneg fun T _ => mm_nonneg M s T
    have := Real.one_le_exp hε0
    nlinarith
  · have hn : PrivLearn.Generic.Neighbors s s' := ⟨i, hi, hss⟩
    have h := hM s s' hn (↑A) A.measurableSet
    simp only [PMF.toMeasure_apply_finset] at h
    have hfin : ∀ s0, ∑ T ∈ A, M s0 T ≠ ⊤ := fun s0 =>
      ENNReal.sum_ne_top.mpr fun T _ => PMF.apply_ne_top _ _
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin s'), ENNReal.ofReal_ne_top⟩) h
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin s'))
        ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal hδ0, ENNReal.toReal_sum (fun T _ => PMF.apply_ne_top _ _),
      ENNReal.toReal_sum (fun T _ => PMF.apply_ne_top _ _)] at h2
    exact h2

end prob
end L31

namespace L31

lemma lin_helper {ι : Type} [Fintype ι] (p : ι → ℝ) (hp : ∑ i, p i = 1) (A : ι → ℝ) (c d : ℝ) :
    ∑ i, p i * (c * A i + d) = c * ∑ i, p i * A i + d := by
  calc ∑ i, p i * (c * A i + d) = ∑ i, (c * (p i * A i) + d * p i) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = c * ∑ i, p i * A i + d * ∑ i, p i := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = _ := by rw [hp, mul_one]

section prob2
variable {U 𝒯 : Type} [Fintype U] [DecidableEq U] [Fintype 𝒯] {r : ℕ}
variable (D : PMF U) (M : (Fin r → U) → PMF 𝒯)
variable [MeasurableSpace 𝒯] [MeasurableSingletonClass 𝒯]

lemma bias {ε δ : ℝ}
    (hM : ContinualCounting.IsApproxDP PrivLearn.Generic.Neighbors (fun s => (M s).toMeasure) ε δ)
    (hε0 : 0 ≤ ε) (hδ0 : 0 ≤ δ) (i : Fin r)
    (Φ : 𝒯 → (Fin r → U) → U → ℝ) (hΦ01 : ∀ T s x, Φ T s x = 0 ∨ Φ T s x = 1)
    (hΦ : ∀ T x s s', pre i.val s = pre i.val s' → Φ T s x = Φ T s' x) :
    ∑ T, ∑ s, wT D M T s * ∑ x, Φ T s x * (cp (wT D M T) i s x - Real.exp ε * Dr D x) ≤ δ ∧
    ∑ T, ∑ s, wT D M T s * ∑ x, Φ T s x * (Dr D x - Real.exp ε * cp (wT D M T) i s x) ≤ δ := by
  set P := ∑ T, ∑ s, wT D M T s * Φ T s (s i) with hPdef
  set Q := ∑ s, io D s * ∑ x, Dr D x * ∑ T, mm M (Function.update s i x) T * Φ T s (s i)
    with hQdef
  have hA : ∑ T, ∑ s, wT D M T s * ∑ x, cp (wT D M T) i s x * Φ T s x = P := by
    refine Finset.sum_congr rfl fun T _ => ?_
    have := tower2 (wT D M T) (wT_nonneg D M T) i (fun _ => 1) (fun s x => Φ T s x)
      (fun _ _ _ => rfl) (fun x s s' h => hΦ T x s s' h)
    simp only [mul_one] at this
    exact this.symm
  have hB : ∑ T, ∑ s, wT D M T s * ∑ x, Φ T s x * Dr D x = Q := by
    have e1 : ∑ T, ∑ s, wT D M T s * ∑ x, Φ T s x * Dr D x =
        ∑ s, io D s * ∑ x, Dr D x * ∑ T, mm M s T * Φ T s x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold wT
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun T _ => by ring
    rw [e1, swap D i (fun s x => ∑ T, mm M s T * Φ T s x)]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [hΦ T (s i) _ s (pre_update i s x)]
  have hP' : P = ∑ s, io D s * ∑ x, Dr D x * ∑ T, mm M s T * Φ T s (s i) := by
    rw [hPdef, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_mul, sum_Dr, one_mul, Finset.mul_sum]
    unfold wT
    exact Finset.sum_congr rfl fun T _ => by ring
  have hdp1 : P ≤ Real.exp ε * Q + δ := by
    rw [hP', hQdef]
    calc ∑ s, io D s * ∑ x, Dr D x * ∑ T, mm M s T * Φ T s (s i)
        ≤ ∑ s, io D s * ∑ x, Dr D x * (Real.exp ε *
            ∑ T, mm M (Function.update s i x) T * Φ T s (s i) + δ) := by
          refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (dp_real M hM hε0 hδ0 s _ i (fun j hj => (Function.update_of_ne hj x s).symm) _
                (fun T => hΦ01 T s (s i))) (Dr_nonneg D x)) (io_nonneg D s)
      _ = Real.exp ε * (∑ s, io D s * ∑ x, Dr D x *
            ∑ T, mm M (Function.update s i x) T * Φ T s (s i)) + δ := by
          simp only [lin_helper _ (sum_Dr D)]
          exact lin_helper _ (sum_io D) _ _ _
  have hdp2 : Q ≤ Real.exp ε * P + δ := by
    rw [hP', hQdef]
    calc ∑ s, io D s * ∑ x, Dr D x * ∑ T, mm M (Function.update s i x) T * Φ T s (s i)
        ≤ ∑ s, io D s * ∑ x, Dr D x * (Real.exp ε * ∑ T, mm M s T * Φ T s (s i) + δ) := by
          refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (dp_real M hM hε0 hδ0 _ s i (fun j hj => Function.update_of_ne hj x s) _
                (fun T => hΦ01 T s (s i))) (Dr_nonneg D x)) (io_nonneg D s)
      _ = Real.exp ε * (∑ s, io D s * ∑ x, Dr D x * ∑ T, mm M s T * Φ T s (s i)) + δ := by
          simp only [lin_helper _ (sum_Dr D)]
          exact lin_helper _ (sum_io D) _ _ _
  have hBsplit : ∀ (a b : ℝ) (G : 𝒯 → (Fin r → U) → U → ℝ),
      ∑ T, ∑ s, wT D M T s * ∑ x, Φ T s x * (a * G T s x + b * Dr D x) =
        a * (∑ T, ∑ s, wT D M T s * ∑ x, G T s x * Φ T s x) +
          b * (∑ T, ∑ s, wT D M T s * ∑ x, Φ T s x * Dr D x) := by
    intro a b G
    have pt : ∀ T s, wT D M T s * ∑ x, Φ T s x * (a * G T s x + b * Dr D x) =
        a * (wT D M T s * ∑ x, G T s x * Φ T s x) + b * (wT D M T s * ∑ x, Φ T s x * Dr D x) := by
      intro T s
      have : ∑ x, Φ T s x * (a * G T s x + b * Dr D x) =
          a * ∑ x, G T s x * Φ T s x + b * ∑ x, Φ T s x * Dr D x := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [this]; ring
    rw [Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun s _ => pt T s]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  constructor
  · have := hBsplit 1 (-Real.exp ε) (fun T s x => cp (wT D M T) i s x)
    simp only [one_mul, neg_mul, ← sub_eq_add_neg] at this
    rw [this, hA, hB]
    linarith
  · have := hBsplit (-Real.exp ε) 1 (fun T s x => cp (wT D M T) i s x)
    simp only [one_mul, neg_mul] at this
    have e : ∀ T s x, Φ T s x * (Dr D x - Real.exp ε * cp (wT D M T) i s x) =
        Φ T s x * (-(Real.exp ε * cp (wT D M T) i s x) + Dr D x) := fun T s x => by ring
    simp only [e]
    rw [this, hA, hB]
    linarith

/-- Total variation-type bias of the clipped weights at step `i`. -/
noncomputable def dsum (w : (Fin r → U) → ℝ) (Dv : U → ℝ) (ε : ℝ) (i : Fin r) (s : Fin r → U) : ℝ :=
  ∑ x, (max (cp w i s x - Real.exp ε * Dv x) 0 + max (Dv x - Real.exp ε * cp w i s x) 0)

lemma dsum_nonneg (w : (Fin r → U) → ℝ) (Dv : U → ℝ) (ε : ℝ) (i : Fin r) (s : Fin r → U) :
    0 ≤ dsum w Dv ε i s :=
  Finset.sum_nonneg fun x _ => add_nonneg (le_max_right _ _) (le_max_right _ _)

lemma max_eq_ind (a : ℝ) : max a 0 = (if 0 < a then 1 else 0) * a := by
  split_ifs with h
  · rw [max_eq_left h.le, one_mul]
  · rw [max_eq_right (not_lt.mp h), zero_mul]

lemma Ed {ε δ : ℝ}
    (hM : ContinualCounting.IsApproxDP PrivLearn.Generic.Neighbors (fun s => (M s).toMeasure) ε δ)
    (hε0 : 0 ≤ ε) (hδ0 : 0 ≤ δ) (i : Fin r) :
    ∑ T, ∑ s, wT D M T s * dsum (wT D M T) (Dr D) ε i s ≤ 2 * δ := by
  let Φ1 : 𝒯 → (Fin r → U) → U → ℝ := fun T s x =>
    if 0 < cp (wT D M T) i s x - Real.exp ε * Dr D x then 1 else 0
  let Φ2 : 𝒯 → (Fin r → U) → U → ℝ := fun T s x =>
    if 0 < Dr D x - Real.exp ε * cp (wT D M T) i s x then 1 else 0
  have h1 := (bias D M hM hε0 hδ0 i Φ1 (fun T s x => by
    simp only [Φ1]; split_ifs <;> simp) (fun T x s s' h => by
    simp only [Φ1]; rw [cp_congr (wT D M T) i h x])).1
  have h2 := (bias D M hM hε0 hδ0 i Φ2 (fun T s x => by
    simp only [Φ2]; split_ifs <;> simp) (fun T x s s' h => by
    simp only [Φ2]; rw [cp_congr (wT D M T) i h x])).2
  have e : ∀ T s, wT D M T s * dsum (wT D M T) (Dr D) ε i s =
      wT D M T s * ∑ x, Φ1 T s x * (cp (wT D M T) i s x - Real.exp ε * Dr D x) +
      wT D M T s * ∑ x, Φ2 T s x * (Dr D x - Real.exp ε * cp (wT D M T) i s x) := by
    intro T s
    rw [← mul_add, ← Finset.sum_add_distrib]
    unfold dsum
    simp only [max_eq_ind, Φ1, Φ2]
  rw [Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun s _ => e T s]
  simp only [Finset.sum_add_distrib]
  linarith

end prob2
end L31

namespace L31

lemma tail_bound {ι : Type} [Fintype ι] (w S : ι → ℝ) (hw : ∀ s, 0 ≤ w s) (a l : ℝ) (hl : 0 ≤ l) :
    ∑ s, w s * (if a ≤ |S s| then 1 else 0) ≤
      Real.exp (-(l * a)) * (∑ s, w s * Real.exp (l * S s) + ∑ s, w s * Real.exp (-l * S s)) := by
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have e1 : 0 ≤ Real.exp (-(l * a)) * (w s * Real.exp (l * S s)) := by
    have := hw s; positivity
  have e2 : 0 ≤ Real.exp (-(l * a)) * (w s * Real.exp (-l * S s)) := by
    have := hw s; positivity
  split_ifs with h
  · rcases le_total 0 (S s) with h0 | h0
    · rw [abs_of_nonneg h0] at h
      have h1 : 1 ≤ Real.exp (-(l * a)) * Real.exp (l * S s) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      have := mul_le_mul_of_nonneg_left h1 (hw s)
      nlinarith
    · rw [abs_of_nonpos h0] at h
      have h1 : 1 ≤ Real.exp (-(l * a)) * Real.exp (-l * S s) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      have := mul_le_mul_of_nonneg_left h1 (hw s)
      nlinarith
  · rw [mul_zero]; linarith

lemma numeric (r k : ℕ) (α ξ : ℝ) (hα0 : 0 < α) (hξ0 : 0 < ξ)
    (hr : 1024 / α ^ 2 * Real.log (4 * ((k : ℝ) + 1) / ξ) ≤ r) :
    2 * (Real.exp (-(α / (4 * Real.exp 1 ^ 2) * ((r : ℝ) * α / 8))) *
      (1 + (α / (4 * Real.exp 1 ^ 2)) ^ 2 * Real.exp 1 ^ 2 / 4) ^ r) ≤
        ξ / (2 * ((k : ℝ) + 1)) := by
  set E := Real.exp 1 with hEdef
  set l := α / (4 * E ^ 2) with hldef
  have hE : 0 < E := Real.exp_pos 1
  have hE2 : E ^ 2 ≤ 16 := by
    have := Real.exp_one_lt_d9
    have : E < 4 := by rw [hEdef]; linarith
    nlinarith
  have h1 : (1 + l ^ 2 * E ^ 2 / 4) ^ r ≤ Real.exp (r * (l ^ 2 * E ^ 2 / 4)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (l ^ 2 * E ^ 2 / 4)]) r
  have h2 : -(l * ((r : ℝ) * α / 8)) + r * (l ^ 2 * E ^ 2 / 4) = -((r : ℝ) * α ^ 2 / (64 * E ^ 2)) := by
    rw [hldef]; field_simp; ring
  have h3 : (r : ℝ) * α ^ 2 / 1024 ≤ (r : ℝ) * α ^ 2 / (64 * E ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hα2 : 0 < α ^ 2 := by positivity
  have hlog : Real.log (4 * ((k : ℝ) + 1) / ξ) ≤ (r : ℝ) * α ^ 2 / 1024 := by
    have h4 := mul_le_mul_of_nonneg_right hr hα2.le
    have e : 1024 / α ^ 2 * Real.log (4 * ((k : ℝ) + 1) / ξ) * α ^ 2 =
        1024 * Real.log (4 * ((k : ℝ) + 1) / ξ) := by field_simp
    rw [e] at h4
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hk : 0 < 4 * ((k : ℝ) + 1) / ξ := by positivity
  calc 2 * (Real.exp (-(l * ((r : ℝ) * α / 8))) * (1 + l ^ 2 * E ^ 2 / 4) ^ r)
      ≤ 2 * (Real.exp (-(l * ((r : ℝ) * α / 8))) * Real.exp (r * (l ^ 2 * E ^ 2 / 4))) := by
        gcongr
    _ = 2 * Real.exp (-((r : ℝ) * α ^ 2 / (64 * E ^ 2))) := by rw [← Real.exp_add, h2]
    _ ≤ 2 * Real.exp (-Real.log (4 * ((k : ℝ) + 1) / ξ)) := by
        gcongr; linarith
    _ = ξ / (2 * ((k : ℝ) + 1)) := by
        rw [Real.exp_neg, Real.exp_log hk]; field_simp; ring

section asm
variable {U : Type} [Fintype U] [DecidableEq U] {r : ℕ}

lemma acc_decomp (w : (Fin r → U) → ℝ) (Dv : U → ℝ) (ε : ℝ) (y : U → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hD : ∀ x, 0 ≤ Dv x) (hε : 0 ≤ ε) (hy : ∀ x, 0 ≤ y x ∧ y x ≤ 1)
    (s : Fin r → U) :
    |∑ i, vv w Dv ε i s (s i) * y (s i) - r * ∑ x, Dv x * y x| ≤
      ∑ i, dsum w Dv ε i s + |Sn w Dv ε y r s| := by
  have hS : Sn w Dv ε y r s = ∑ i, Z w Dv ε y i s := by
    unfold Sn
    congr 1
    ext i
    simp
  have hc : ∀ i, |cc w Dv ε y i s - ∑ x, Dv x * y x| ≤ dsum w Dv ε i s := by
    intro i
    unfold cc dsum
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
    have e : cp w i s x * (vv w Dv ε i s x * y x) - Dv x * y x =
        (cp w i s x * vv w Dv ε i s x - Dv x) * y x := by ring
    rw [e, abs_mul]
    have hyx := hy x
    have h1 : |cp w i s x * vv w Dv ε i s x - Dv x| ≤
        max (cp w i s x - Real.exp ε * Dv x) 0 + max (Dv x - Real.exp ε * cp w i s x) 0 :=
      clip_err ε (cp w i s x) (Dv x) hε (cp_nonneg w hw i s x) (hD x)
    have h2 : |y x| ≤ 1 := by rw [abs_of_nonneg hyx.1]; exact hyx.2
    calc |cp w i s x * vv w Dv ε i s x - Dv x| * |y x|
        ≤ |cp w i s x * vv w Dv ε i s x - Dv x| * 1 :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact h1
  have key : ∑ i, vv w Dv ε i s (s i) * y (s i) - r * ∑ x, Dv x * y x =
      ∑ i, Z w Dv ε y i s + ∑ i, (cc w Dv ε y i s - ∑ x, Dv x * y x) := by
    unfold Z
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [key, ← hS]
  calc |Sn w Dv ε y r s + ∑ i, (cc w Dv ε y i s - ∑ x, Dv x * y x)|
      ≤ |Sn w Dv ε y r s| + |∑ i, (cc w Dv ε y i s - ∑ x, Dv x * y x)| := abs_add_le _ _
    _ ≤ |Sn w Dv ε y r s| + ∑ i, |cc w Dv ε y i s - ∑ x, Dv x * y x| :=
        add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ |Sn w Dv ε y r s| + ∑ i, dsum w Dv ε i s :=
        add_le_add le_rfl (Finset.sum_le_sum fun i _ => hc i)
    _ = _ := add_comm _ _

open IsRandomnessNecessaryADA.Plain

lemma iid_apply (D : PMF U) : ∀ (n : ℕ) (s : Fin n → U), iid D n s = ∏ j, D (s j)
  | 0, s => by
    rw [iid, PMF.pure_apply, if_pos (Subsingleton.elim _ _)]
    simp
  | n + 1, s => by
    rw [iid, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (s 0)]
    · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (Fin.tail s)]
      · rw [if_pos (Fin.cons_self_tail s).symm, iid_apply D n, Fin.prod_univ_succ]
        rfl
      · intro b _ hb
        rw [if_neg]
        intro h
        apply hb
        rw [h, Fin.tail_cons]
      · simp
    · intro b _ hb
      rw [PMF.map_apply]
      have : ∀ t, ¬ (s = Fin.cons b t) := fun t h => hb (by rw [h, Fin.cons_zero])
      simp [this]
    · simp

lemma io_eq (D : PMF U) (s : Fin r → U) : (iid D r s).toReal = io D s := by
  rw [iid_apply, ENNReal.toReal_prod]
  rfl

variable {𝒯 : Type} [Fintype 𝒯]

lemma joint_apply (D : PMF U) (M : (Fin r → U) → PMF 𝒯) (s : Fin r → U) (T : 𝒯) :
    ((iid D r).bind fun s => (M s).map fun T => (s, T)) (s, T) = iid D r s * M s T := by
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single s]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single T]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      apply hb
      exact (Prod.mk.inj h).2.symm
    · simp
  · intro b _ hb
    rw [PMF.map_apply]
    have : ∀ t, ¬ ((s, T) = (b, t)) := fun t h => hb (Prod.mk.inj h).1.symm
    simp [this]
  · simp

end asm
end L31

namespace L31
section final
open IsRandomnessNecessaryADA.Plain
variable {U 𝒯 : Type} [Fintype U] [DecidableEq U] [Fintype 𝒯] {r : ℕ}

noncomputable def yq {k : ℕ} (f : Fin k → 𝒯 → StatisticalQuery U) (T : 𝒯) (q : Option (Fin k))
    (x : U) : ℝ :=
  Option.elim q 1 (fun t => ((f t T x : Set.Icc (0 : ℝ) 1) : ℝ))

lemma yq_none {k : ℕ} (f : Fin k → 𝒯 → StatisticalQuery U) (T : 𝒯) (x : U) :
    yq f T none x = 1 := rfl

lemma yq_some {k : ℕ} (f : Fin k → 𝒯 → StatisticalQuery U) (T : 𝒯) (t : Fin k) (x : U) :
    yq f T (some t) x = (f t T x : ℝ) := rfl

lemma yq_mem {k : ℕ} (f : Fin k → 𝒯 → StatisticalQuery U) (T : 𝒯) (q : Option (Fin k)) (x : U) :
    0 ≤ yq f T q x ∧ yq f T q x ≤ 1 := by
  cases q with
  | none => rw [yq_none]; norm_num
  | some t => rw [yq_some]; exact ⟨(f t T x).2.1, (f t T x).2.2⟩

noncomputable def Xs (D : PMF U) (M : (Fin r → U) → PMF 𝒯) (ε : ℝ) (T : 𝒯) (s : Fin r → U) : ℝ :=
  ∑ i, dsum (wT D M T) (Dr D) ε i s

noncomputable def Sq {k : ℕ} (D : PMF U) (M : (Fin r → U) → PMF 𝒯) (ε : ℝ)
    (f : Fin k → 𝒯 → StatisticalQuery U) (q : Option (Fin k)) (T : 𝒯) (s : Fin r → U) : ℝ :=
  Sn (wT D M T) (Dr D) ε (yq f T q) r s

def Good {k : ℕ} (D : PMF U) (ε α : ℝ) (f : Fin k → 𝒯 → StatisticalQuery U) (T : 𝒯)
    (s : Fin r → U) : Prop :=
  ∃ u ∈ NondualOpt.cappedSimplex r 8, HierADA.penalty r u ≤ ε ^ 2 ∧
    ∀ t : Fin k, |∑ i, u i * (f t T (s i) : ℝ) - populationMean D (f t T)| ≤ α

lemma good_of (D : PMF U) (M : (Fin r → U) → PMF 𝒯) (k : ℕ) (ε α : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hr1 : 1 ≤ r) (f : Fin k → 𝒯 → StatisticalQuery U)
    (T : 𝒯) (s : Fin r → U)
    (h1 : Xs D M ε T s ≤ r * α / 8) (h2 : ∀ q, |Sq D M ε f q T s| < r * α / 8) :
    Good D ε α f T s := by
  have hv : ∀ i, Real.exp (-ε) ≤ vv (wT D M T) (Dr D) ε i s (s i) ∧
      vv (wT D M T) (Dr D) ε i s (s i) ≤ Real.exp ε :=
    fun i => ⟨clipv_ge ε _ _, clipv_le ε hε0 _ _⟩
  unfold Xs at h1
  have hsum : |∑ i, vv (wT D M T) (Dr D) ε i s (s i) - r| ≤ r * α / 4 := by
    have h := acc_decomp (wT D M T) (Dr D) ε (yq f T none) (wT_nonneg D M T) (Dr_nonneg D) hε0
      (yq_mem f T none) s
    simp only [yq_none, mul_one, sum_Dr] at h
    have := h2 none
    unfold Sq at this
    linarith
  have hacc : ∀ t, |∑ i, vv (wT D M T) (Dr D) ε i s (s i) * (f t T (s i) : ℝ) -
      r * populationMean D (f t T)| ≤ r * α / 4 := by
    intro t
    have h := acc_decomp (wT D M T) (Dr D) ε (yq f T (some t)) (wT_nonneg D M T) (Dr_nonneg D) hε0
      (yq_mem f T (some t)) s
    simp only [yq_some] at h
    have := h2 (some t)
    unfold Sq at this
    have e : populationMean D (f t T) = ∑ x, Dr D x * (f t T x : ℝ) := rfl
    rw [e]
    linarith
  have hμ : ∀ t, 0 ≤ populationMean D (f t T) ∧ populationMean D (f t T) ≤ 1 := by
    intro t
    have e : populationMean D (f t T) = ∑ x, Dr D x * (f t T x : ℝ) := rfl
    rw [e]
    constructor
    · exact Finset.sum_nonneg fun x _ => mul_nonneg (Dr_nonneg D x) (f t T x).2.1
    · calc ∑ x, Dr D x * (f t T x : ℝ) ≤ ∑ x, Dr D x * 1 :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (f t T x).2.2 (Dr_nonneg D x)
        _ = 1 := by simp [sum_Dr]
  exact det_finish r k hr1 ε α hε0 hε1 hα0 hα1 _ hv hsum (fun t i => (f t T (s i) : ℝ)) _ hμ hacc

variable [MeasurableSpace 𝒯] [MeasurableSingletonClass 𝒯]

open Classical in
lemma main_real (D : PMF U) (k : ℕ) (ε α ξ δ : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hδ0 : 0 < δ) (hδ : δ ≤ α * ξ / 32)
    (hr : 1024 / α ^ 2 * Real.log (4 * ((k : ℝ) + 1) / ξ) ≤ r)
    (M : (Fin r → U) → PMF 𝒯)
    (hM : ContinualCounting.IsApproxDP PrivLearn.Generic.Neighbors (fun s => (M s).toMeasure) ε δ)
    (f : Fin k → 𝒯 → StatisticalQuery U) :
    ∑ T, ∑ s, wT D M T s * (if Good D ε α f T s then (0 : ℝ) else 1) ≤ ξ := by
  have hlogpos : 0 < Real.log (4 * ((k : ℝ) + 1) / ξ) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hξ0]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hrpos : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) hr
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hrpos)
  set c := (r : ℝ) * α / 8 with hcdef
  have hc : 0 < c := by positivity
  have hpt : ∀ T s, (if Good D ε α f T s then (0 : ℝ) else 1) ≤
      (if c < Xs D M ε T s then 1 else 0) +
        ∑ q, (if c ≤ |Sq D M ε f q T s| then (1 : ℝ) else 0) := by
    intro T s
    have hnn : 0 ≤ ∑ q : Option (Fin k), (if c ≤ |Sq D M ε f q T s| then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun q _ => by split_ifs <;> norm_num
    by_cases h1 : c < Xs D M ε T s
    · rw [if_pos h1]; split_ifs <;> linarith
    · by_cases h2 : ∃ q, c ≤ |Sq D M ε f q T s|
      · obtain ⟨q, hq⟩ := h2
        have h3 : (1 : ℝ) ≤ ∑ q : Option (Fin k), (if c ≤ |Sq D M ε f q T s| then (1 : ℝ) else 0) := by
          have := Finset.single_le_sum
            (f := fun q : Option (Fin k) => if c ≤ |Sq D M ε f q T s| then (1 : ℝ) else 0)
            (fun q _ => by split_ifs <;> norm_num) (Finset.mem_univ q)
          simp only [if_pos hq] at this
          exact this
        rw [if_neg h1]; split_ifs <;> linarith
      · have hg : Good D ε α f T s := good_of D M k ε α hε0 hε1 hα0 hα1 hr1 f T s (not_lt.mp h1)
          (fun q => lt_of_not_ge (fun h => h2 ⟨q, h⟩))
        rw [if_pos hg]
        have : (0 : ℝ) ≤ if c < Xs D M ε T s then 1 else 0 := by split_ifs <;> norm_num
        linarith
  have hE1 : ∑ T, ∑ s, wT D M T s * (if c < Xs D M ε T s then (1 : ℝ) else 0) ≤ ξ / 2 := by
    have hX0 : ∀ T s, 0 ≤ Xs D M ε T s := fun T s =>
      Finset.sum_nonneg fun i _ => dsum_nonneg _ _ _ _ _
    have ex : ∑ T, ∑ s, wT D M T s * Xs D M ε T s =
        ∑ i, ∑ T, ∑ s, wT D M T s * dsum (wT D M T) (Dr D) ε i s := by
      unfold Xs
      simp only [Finset.mul_sum]
      calc ∑ T, ∑ s, ∑ i, wT D M T s * dsum (wT D M T) (Dr D) ε i s
          = ∑ T, ∑ i, ∑ s, wT D M T s * dsum (wT D M T) (Dr D) ε i s :=
            Finset.sum_congr rfl fun T _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    calc ∑ T, ∑ s, wT D M T s * (if c < Xs D M ε T s then (1 : ℝ) else 0)
        ≤ ∑ T, ∑ s, wT D M T s * Xs D M ε T s / c := by
          refine Finset.sum_le_sum fun T _ => Finset.sum_le_sum fun s _ => ?_
          rw [mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (wT_nonneg D M T s)
          split_ifs with h
          · rw [le_div_iff₀ hc]; linarith
          · exact div_nonneg (hX0 T s) hc.le
      _ = (∑ T, ∑ s, wT D M T s * Xs D M ε T s) / c := by simp only [Finset.sum_div]
      _ = (∑ i, ∑ T, ∑ s, wT D M T s * dsum (wT D M T) (Dr D) ε i s) / c := by rw [ex]
      _ ≤ (∑ _i : Fin r, 2 * δ) / c :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => Ed D M hM hε0 hδ0.le i) hc.le
      _ ≤ ξ / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_le_iff₀ hc,
            hcdef]
          nlinarith [mul_le_mul_of_nonneg_left hδ hrpos.le]
  set l := α / (4 * Real.exp 1 ^ 2) with hldef
  have hE1' : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hl0 : 0 ≤ l := by positivity
  have hl : |l| * Real.exp 1 ≤ 1 := by
    rw [abs_of_nonneg hl0, hldef, div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  have hl' : |-l| * Real.exp 1 ≤ 1 := by rwa [abs_neg]
  set qf := 1 + l ^ 2 * Real.exp 1 ^ 2 / 4 with hqf
  have hE2 : ∀ q, ∑ T, ∑ s, wT D M T s * (if c ≤ |Sq D M ε f q T s| then (1 : ℝ) else 0) ≤
      ξ / (2 * ((k : ℝ) + 1)) := by
    intro q
    have hT : ∀ T, ∑ s, wT D M T s * (if c ≤ |Sq D M ε f q T s| then (1 : ℝ) else 0) ≤
        2 * (Real.exp (-(l * c)) * qf ^ r) * ∑ s, wT D M T s := by
      intro T
      refine le_trans (tail_bound (wT D M T) (fun s => Sq D M ε f q T s) (wT_nonneg D M T) c l hl0) ?_
      have m1 := mgf_iter (wT D M T) (Dr D) ε (yq f T q) (wT_nonneg D M T) hε0 hε1 (yq_mem f T q)
        l hl r
      have m2 := mgf_iter (wT D M T) (Dr D) ε (yq f T q) (wT_nonneg D M T) hε0 hε1 (yq_mem f T q)
        (-l) hl' r
      rw [neg_sq] at m2
      have he : 0 ≤ Real.exp (-(l * c)) := (Real.exp_pos _).le
      calc Real.exp (-(l * c)) * (∑ s, wT D M T s * Real.exp (l * Sq D M ε f q T s) +
            ∑ s, wT D M T s * Real.exp (-l * Sq D M ε f q T s))
          ≤ Real.exp (-(l * c)) * (qf ^ r * ∑ s, wT D M T s + qf ^ r * ∑ s, wT D M T s) :=
            mul_le_mul_of_nonneg_left (add_le_add m1 m2) he
        _ = _ := by ring
    calc ∑ T, ∑ s, wT D M T s * (if c ≤ |Sq D M ε f q T s| then (1 : ℝ) else 0)
        ≤ ∑ T, 2 * (Real.exp (-(l * c)) * qf ^ r) * ∑ s, wT D M T s :=
          Finset.sum_le_sum fun T _ => hT T
      _ = 2 * (Real.exp (-(l * c)) * qf ^ r) := by rw [← Finset.mul_sum, sum_wT, mul_one]
      _ ≤ ξ / (2 * ((k : ℝ) + 1)) := numeric r k α ξ hα0 hξ0 hr
  have ex2 : ∑ T, ∑ s, wT D M T s * ∑ q, (if c ≤ |Sq D M ε f q T s| then (1 : ℝ) else 0) =
      ∑ q, ∑ T, ∑ s, wT D M T s * (if c ≤ |Sq D M ε f q T s| then (1 : ℝ) else 0) := by
    simp only [Finset.mul_sum]
    calc ∑ T, ∑ s, ∑ q, wT D M T s * (if c ≤ |Sq D M ε f q T s| then (1 : ℝ) else 0)
        = ∑ T, ∑ q, ∑ s, wT D M T s * (if c ≤ |Sq D M ε f q T s| then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun T _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  calc ∑ T, ∑ s, wT D M T s * (if Good D ε α f T s then (0 : ℝ) else 1)
      ≤ ∑ T, ∑ s, wT D M T s * ((if c < Xs D M ε T s then 1 else 0) +
          ∑ q, (if c ≤ |Sq D M ε f q T s| then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun T _ => Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (hpt T s) (wT_nonneg D M T s)
    _ = ∑ T, ∑ s, wT D M T s * (if c < Xs D M ε T s then (1 : ℝ) else 0) +
        ∑ q, ∑ T, ∑ s, wT D M T s * (if c ≤ |Sq D M ε f q T s| then (1 : ℝ) else 0) := by
        rw [← ex2]
        simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ ξ / 2 + ∑ _q : Option (Fin k), ξ / (2 * ((k : ℝ) + 1)) :=
        add_le_add hE1 (Finset.sum_le_sum fun q _ => hE2 q)
    _ = ξ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring

end final
end L31

open MeasureTheory IsRandomnessNecessaryADA.Plain in
theorem solution {U 𝒯 : Type} [Fintype U] [Fintype 𝒯] [MeasurableSpace 𝒯]
    [MeasurableSingletonClass 𝒯] (D : PMF U) (r k : ℕ) (ε α ξ δ : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδ : δ ≤ α * ξ / 32)
    (hr : 1024 / α ^ 2 * Real.log (4 * ((k : ℝ) + 1) / ξ) ≤ r)
    (M : (Fin r → U) → PMF 𝒯) (hM : ContinualCounting.IsApproxDP PrivLearn.Generic.Neighbors (fun s => (M s).toMeasure) ε δ)
    (f : Fin k → 𝒯 → StatisticalQuery U) :
    ((iid D r).bind fun s => (M s).map fun T => (s, T)).toOuterMeasure
      {x | ¬ ∃ u ∈ NondualOpt.cappedSimplex r 8, HierADA.penalty r u ≤ ε ^ 2 ∧
          ∀ t : Fin k, |∑ i, u i * (f t x.2 (x.1 i) : ℝ) - populationMean D (f t x.2)| ≤ α}
      ≤ ENNReal.ofReal ξ := by
  classical
  have hmain := L31.main_real D k ε α ξ δ hε0 hε1 hα0 hα1 hξ0 hξ1 hδ0 hδ hr M hM f
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hfin : ∀ p : (Fin r → U) × 𝒯,
      Set.indicator {x : (Fin r → U) × 𝒯 | ¬ L31.Good D ε α f x.2 x.1}
        ((iid D r).bind fun s => (M s).map fun T => (s, T)) p ≠ ⊤ := by
    intro p
    rw [Set.indicator_apply]
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top
  change (∑ p, Set.indicator {x : (Fin r → U) × 𝒯 | ¬ L31.Good D ε α f x.2 x.1}
    ((iid D r).bind fun s => (M s).map fun T => (s, T)) p) ≤ ENNReal.ofReal ξ
  rw [ENNReal.le_ofReal_iff_toReal_le (ENNReal.sum_ne_top.mpr fun p _ => hfin p) hξ0.le,
    ENNReal.toReal_sum (fun p _ => hfin p)]
  refine le_trans (le_of_eq ?_) hmain
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Set.indicator_apply]
  by_cases hg : L31.Good D ε α f T s
  · rw [if_neg (show ¬ ((s, T) ∈ {x : (Fin r → U) × 𝒯 | ¬ L31.Good D ε α f x.2 x.1}) from
      fun h => h hg), if_pos hg]
    simp
  · rw [if_pos (show (s, T) ∈ {x : (Fin r → U) × 𝒯 | ¬ L31.Good D ε α f x.2 x.1} from hg),
      if_neg hg, L31.joint_apply, ENNReal.toReal_mul, L31.io_eq]
    unfold L31.wT L31.mm
    ring
