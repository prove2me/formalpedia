-- Prove2me | solution 1 for XYSort.sample_linear_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-15T21:06:11.869098+00:00
-- url     : https://prove2.me/submissions/bd7da664-be8b-4a16-98c1-123eedd47031

import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
## Sampling linear inequalities, Claim 4.1

For a fixed system of m inequalities in q real variables, count its possible
sets of violated rows. A lower-tail estimate bounds the probability that
any one of the large violation sets is underrepresented in the sample.
The resulting guarantee holds for every assignment at once.
-/

namespace XYSort.Subsampling
open Finset Filter

/-! ### Shattered rows are linearly independent, so the VC dimension is at most q. -/

section
variable {m q : ℕ}

noncomputable def violations (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ) (x : Fin q → ℝ) :=
  univ.filter (fun i => (∑ j, A i j * x j) < b i)

noncomputable def patterns (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ) : Finset (Finset (Fin m)) := by
  classical
  exact univ.filter (fun S => ∃ x, violations A b x = S)

theorem mem_patterns {A : Fin m → Fin q → ℝ} {b : Fin m → ℝ} {S : Finset (Fin m)} :
    S ∈ patterns A b ↔ ∃ x, violations A b x = S := by
  classical
  simp [patterns]

/-- If all violation patterns on S are realized, then the rows in S are independent.
For a putative dependence, choose two assignments that violate exactly its negative
and positive supports respectively. Their difference tests the dependence. -/
theorem shattered_independent (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ)
    (S : Finset (Fin m)) (h : (patterns A b).Shatters S) :
    LinearIndepOn ℝ A (↑S : Set (Fin m)) := by
  rw [linearIndepOn_finset_iff]
  intro c hc
  have realize (P : Fin m → Prop) [DecidablePred P] :
      ∃ x : Fin q → ℝ, ∀ i ∈ S, (∑ j, A i j * x j) < b i ↔ P i := by
    obtain ⟨U,hU,he⟩ := h (filter_subset P S)
    obtain ⟨x,rfl⟩ := mem_patterns.mp hU
    refine ⟨x,fun i hi => ?_⟩
    simpa [violations,hi] using (show i ∈ S ∩ violations A b x ↔ i ∈ S.filter P by rw [he])
  obtain ⟨x,hx⟩ := realize (fun i => c i < 0)
  obtain ⟨y,hy⟩ := realize (fun i => 0 < c i)
  let w (i : Fin m) := c i * ((∑ j, A i j * x j) - ∑ j, A i j * y j)
  have hpos (i : Fin m) (hi : i ∈ S) (hne : c i ≠ 0) : 0 < w i := by
    rcases lt_or_gt_of_ne hne with hneg|hpos
    · have ha := (hx i hi).mpr hneg
      have hb := le_of_not_gt (mt (hy i hi).mp (not_lt_of_ge hneg.le))
      exact mul_pos_of_neg_of_neg hneg (sub_neg.mpr (ha.trans_le hb))
    · have ha := (hy i hi).mpr hpos
      have hb := le_of_not_gt (mt (hx i hi).mp (not_lt_of_ge hpos.le))
      exact mul_pos hpos (sub_pos.mpr (ha.trans_le hb))
  have hd (u : Fin q → ℝ) : ∑ i ∈ S, c i * (∑ j, A i j * u j) = 0 := by
    have hj (j : Fin q) : ∑ i ∈ S, c i * A i j = 0 := by
      simpa [Finset.sum_apply,Pi.smul_apply] using congrFun hc j
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul,hj,zero_mul]
    simp
  have hz : ∑ i ∈ S, w i = 0 := by
    simp only [w, mul_sub, sum_sub_distrib, hd,sub_self]
  intro i hi
  by_contra he
  apply (ne_of_gt (sum_pos' (f := w) (s := S) ?_ ⟨i,hi,hpos i hi he⟩)) hz
  intro j hj
  by_cases h0 : c j = 0
  · simp [w,h0]
  exact (hpos j hj h0).le

private theorem small_sets (m d : ℕ) : ∑ i ∈ Iic d, m.choose i ≤ (m+1)^d := by
  have he : Iic d = range (d+1) := by ext i; simp
  rw [he]
  clear he
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    calc
      _ ≤ (m+1)^d + m^(d+1) := Nat.add_le_add ih (Nat.choose_le_pow _ _)
      _ ≤ (m+1)^d + (m+1)^d*m :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ m) d)) _
      _ = _ := by ring

theorem sign_count_sharp (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ) :
    (patterns A b).card ≤ (m+1)^q := by
  have hv : (patterns A b).vcDim ≤ q := by
    apply Finset.sup_le
    intro S hS
    have hi := shattered_independent A b S (mem_shatterer.mp hS)
    have hc := hi.fintype_card_le_finrank
    simpa [Module.finrank_pi] using hc
  apply (card_le_card_shatterer _).trans
  apply (card_shatterer_le_sum_vcDim (𝒜 := patterns A b)).trans
  rw [Fintype.card_fin]
  exact (small_sets _ _).trans (Nat.pow_le_pow_right (Nat.succ_pos m) hv)

theorem sign_count (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ) :
    (patterns A b).card ≤ (m+1)^(q+1) :=
  (sign_count_sharp A b).trans (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ _))

end

/-! ### Exponential moment and union bounds for independent samples with replacement. -/

section
variable {s : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]

private theorem single_moment (p : Ω → Prop) [DecidablePred p] :
    (∑ w, Real.exp (-(if p w then 1 else 0 : ℝ))) ≤
    Real.exp (-(((univ.filter p).card : ℝ) / Fintype.card Ω) * (5/8)) * Fintype.card Ω := by
  have h1 : Real.exp (-1) ≤ (3:ℝ)/8 := by
    have he : (8:ℝ)/3 ≤ Real.exp 1 := by
      have h := pow_le_pow_left₀ (show 0 ≤ (1:ℝ)/32 + 1 by norm_num)
        (Real.add_one_le_exp ((1:ℝ)/32)) 32
      rw [← Real.exp_nat_mul, show (↑(32:ℕ) : ℝ) * (1/32) = 1 by norm_num] at h
      exact le_trans (by norm_num) h
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ ∑ w, (1 - (if p w then 1 else 0 : ℝ) * (5/8)) := by
      apply sum_le_sum
      intro w _
      split
      · linarith
      · simp
    _ = (-(((univ.filter p).card : ℝ) / Fintype.card Ω) * (5/8) + 1) * Fintype.card Ω := by
      rw [sum_sub_distrib, ← sum_mul, sum_boole, sum_const, card_univ, nsmul_eq_mul]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hc.le

theorem sharp_tail (bad : Fin s → Ω → Prop) [∀ i, DecidablePred (bad i)]
    (k : ℕ) (μ : ℝ)
    (hμ : μ ≤ ∑ i, ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω) :
    ((univ.filter (fun x : Fin s → Ω => (univ.filter (fun i => bad i (x i))).card ≤ k)).card : ℝ) ≤
      Real.exp ((k:ℝ) - μ * (5/8)) * (Fintype.card (Fin s → Ω) : ℝ) := by
  let S := fun x : Fin s → Ω => (univ.filter (fun i => bad i (x i))).card
  let B := univ.filter (fun x : Fin s → Ω => S x ≤ k)
  let f := fun i w => Real.exp (-(if bad i w then 1 else 0 : ℝ))
  let q := fun i => ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω
  have point (x : Fin s → Ω) : Real.exp (-(S x : ℝ)) = ∏ i, f i (x i) := by
    unfold S f
    rw [← Real.exp_sum, sum_neg_distrib, sum_boole]
  have lim : (∑ x : Fin s → Ω, Real.exp (-(S x : ℝ))) ≤
      Real.exp (-(μ * (5/8))) * (Fintype.card (Fin s → Ω) : ℝ) := by
    simp_rw [point]
    rw [← Fintype.prod_sum (κ := fun _ : Fin s => Ω) f]
    calc
      _ ≤ ∏ i, (Real.exp (-(q i) * (5/8)) * Fintype.card Ω) := by
        refine prod_le_prod (fun i _ => sum_nonneg fun w _ => (Real.exp_pos _).le) ?_
        exact fun i _ => single_moment (bad i)
      _ = Real.exp (-(∑ i, q i) * (5/8)) * (Fintype.card (Fin s → Ω) : ℝ) := by
        rw [prod_mul_distrib, ← Real.exp_sum, ← sum_mul, sum_neg_distrib,
          prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Real.exp_le_exp.mpr
        change μ ≤ ∑ i, q i at hμ
        linarith
  calc
    (B.card : ℝ) = ∑ _x ∈ B, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ B, Real.exp k * Real.exp (-(S x : ℝ)) := by
      apply sum_le_sum
      intro x hx
      rw [← Real.exp_add, Real.one_le_exp_iff]
      exact sub_nonneg.mpr (Nat.cast_le.mpr (mem_filter.mp hx).2)
    _ ≤ ∑ x : Fin s → Ω, Real.exp k * Real.exp (-(S x : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum, sub_eq_add_neg, Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left lim (Real.exp_pos _).le

theorem sharp_union {α : Type} [DecidableEq Ω]
    (F : Finset α) (bad : α → Fin s → Ω → Prop)
    [∀ a i, DecidablePred (bad a i)] (k : ℕ) (μ : ℝ)
    (hμ : ∀ a ∈ F, μ ≤ ∑ i, ((univ.filter (bad a i)).card : ℝ) / Fintype.card Ω) :
    ((F.biUnion (fun a => univ.filter (fun x : Fin s → Ω =>
      (univ.filter (fun i => bad a i (x i))).card ≤ k))).card : ℝ) ≤
      (F.card : ℝ) * Real.exp ((k:ℝ) - μ * (5/8)) * (Fintype.card (Fin s → Ω) : ℝ) := by
  let B := fun a => univ.filter (fun x : Fin s → Ω =>
    (univ.filter (fun i => bad a i (x i))).card ≤ k)
  calc
    ((F.biUnion B).card : ℝ) ≤ ((∑ a ∈ F, (B a).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _a ∈ F, Real.exp ((k:ℝ) - μ * (5/8)) * (Fintype.card (Fin s → Ω) : ℝ) := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun a ha => sharp_tail (bad a) k μ (hμ a ha)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]

end

/-! ### The sample size absorbs every polynomial bound on the row count. -/

def ell (n : ℕ) := Nat.clog 2 (2*n)

private theorem log_le_ell {n : ℕ} (hn : 2 ≤ n) : Real.log n ≤ (ell n : ℝ) := by
  have ht : n ≤ 2^ell n :=
    (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) _)
  have h : (n:ℝ) ≤ (2:ℝ)^ell n := by exact_mod_cast ht
  have hp : 0 < n := by omega
  apply (Real.log_le_log (by positivity) h).trans
  rw [Real.log_pow]
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact mul_le_of_le_one_right (by positivity) h2

private theorem pattern_decay {n q c m : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q)
    (hm : m+1 ≤ n^c) (hl : 8*(2*c+10) ≤ ell n) :
    (((m+1)^(q+1) : ℕ) : ℝ) * Real.exp (-((q:ℝ) * (ell n:ℝ)^2 / 8)) ≤
      1 / (n:ℝ)^10 := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have he : (8:ℝ)*(2*(c:ℝ)+10) ≤ ell n := by exact_mod_cast hl
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hr : (c:ℝ)*(q+1)+10 ≤ q*(2*(c:ℝ)+10) := by nlinarith
  have hprod : ((c:ℝ)*(q+1)+10) * Real.log n ≤ q*(ell n:ℝ)^2 / 8 := by
    calc
      _ ≤ (q*(2*(c:ℝ)+10)) * (ell n:ℝ) :=
        mul_le_mul hr (log_le_ell hn) (Real.log_natCast_nonneg _) (by positivity)
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (q:ℝ)*ell n by positivity)]
  calc
    _ ≤ (((n^c)^(q+1) : ℕ) : ℝ) * Real.exp (-((q:ℝ) * (ell n:ℝ)^2 / 8)) := by
      gcongr
    _ = Real.exp (((c:ℝ)*(q+1)) * Real.log n - (q:ℝ)*(ell n:ℝ)^2/8) := by
      rw [← pow_mul, Nat.cast_pow, ← Real.exp_log (pow_pos hp (c*(q+1))),
        Real.log_pow, ← Real.exp_add]
      push_cast
      ring_nf
    _ ≤ Real.exp (-(10 * Real.log n)) := by
      rw [Real.exp_le_exp]
      linarith
    _ = _ := by
      rw [Real.exp_neg, show (10:ℝ) = ↑(10:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hp,
        one_div]

def sampleErrors {m s : ℕ} (D : Finset (Fin m)) (x : Fin s → Fin m) : ℕ :=
  (univ.filter (fun i => x i ∈ D)).card

theorem subsample {n q m c H s : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q)
    (hm : m+1 ≤ n^c) (hl : 8*(2*c+10) ≤ ell n)
    (hm' : 0 < m) (hH : 0 < H) (hs : q*H*(ell n)^2 ≤ s)
    (F : Finset (Finset (Fin m))) (hF : F.card ≤ (m+1)^(q+1)) :
    ∃ B : Finset (Fin s → Fin m),
      (B.card : ℝ) / Fintype.card (Fin s → Fin m) ≤ 1 / (n:ℝ)^10 ∧
      ∀ x ∉ B, ∀ D ∈ F, 2*H*sampleErrors D x ≤ s → H*D.card ≤ m := by
  have : NeZero m := ⟨hm'.ne'⟩
  let G := F.filter fun D => m < H*D.card
  let bad := fun (D : Finset (Fin m)) (_ : Fin s) (j : Fin m) => j ∈ D
  have hp : (0:ℝ) < H := by positivity
  have mp : (0:ℝ) < m := by positivity
  have high : ∀ D ∈ G, (s:ℝ)/H ≤
      ∑ i, ((univ.filter (bad D i)).card : ℝ) / Fintype.card (Fin m) := by
    intro D hD
    have h : (m:ℝ) ≤ H*(D.card:ℝ) := by exact_mod_cast (mem_filter.mp hD).2.le
    have eq (i : Fin s) : univ.filter (bad D i) = D := by ext; simp [bad]
    simp_rw [eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_div_assoc, div_le_div_iff₀ hp mp]
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) s)]
  have prob := sharp_union G bad (s/(2*H)) ((s:ℝ)/H) high
  have expb : ((s/(2*H) : ℕ):ℝ) - (s:ℝ)/H*(5/8) ≤ -((q:ℝ)*(ell n:ℝ)^2/8) := by
    have h1 : ((s/(2*H) : ℕ):ℝ)*(2*H) ≤ (s:ℝ) := by
      exact_mod_cast Nat.div_mul_le_self s (2*H)
    have h2 : (q:ℝ)*H*(ell n:ℝ)^2 ≤ (s:ℝ) := by exact_mod_cast hs
    field_simp
    linarith only [h1,h2]
  have pos : 0 < (Fintype.card (Fin s → Fin m):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have gc : G.card ≤ (m+1)^(q+1) := (card_filter_le _ _).trans hF
  have pr := (div_le_iff₀ pos).mpr prob
  refine ⟨_,pr.trans (le_trans ?_ (pattern_decay hn hq hm hl)),?_⟩
  · exact mul_le_mul (Nat.cast_le.mpr gc) (Real.exp_le_exp.mpr expb)
      (Real.exp_pos _).le (by positivity)
  intro x hx D hD low
  by_contra! hn
  exact hx (mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hD,hn⟩,mem_filter.mpr ⟨mem_univ x,
    (Nat.le_div_iff_mul_le (by positivity : 0 < 2*H)).mpr
      ((Nat.mul_comm _ _).trans_le low)⟩⟩)

end XYSort.Subsampling

open XYSort.Subsampling
open Finset Filter

theorem solution (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m q H : ℕ, 0 < m → m ≤ n^c → 1 ≤ q → 0 < H →
      ∀ (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ),
      let s := q * H * (Nat.clog 2 (2*n))^2
      ∃ bad : Finset (Fin s → Fin m),
        (bad.card : ℝ) / Fintype.card (Fin s → Fin m) ≤ 1 / (n:ℝ)^10 ∧
        ∀ x ∉ bad, ∀ z : Fin q → ℝ,
          let violated := univ.filter fun i => (∑ j, A i j * z j) < b i
          2 * H * (univ.filter fun t => x t ∈ violated).card ≤ s →
            H * violated.card ≤ m := by
  let K := 8 * (2 * (c+1) + 10)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (2^K)] with n hn hk
  intro m q H hm hp hq hH A b s
  have hle : m+1 ≤ n^(c+1) := by
    rw [pow_succ]
    nlinarith
  have hlarge : K ≤ ell n := by
    rw [← Nat.clog_pow 2 K (by decide)]
    exact Nat.clog_mono_right 2 (by omega)
  obtain ⟨bad,prob,good⟩ := subsample hn hq hle hlarge hm hH le_rfl _ (sign_count A b)
  exact ⟨bad,prob,fun x hx z => good x hx _ (mem_patterns.mpr ⟨z,rfl⟩)⟩
