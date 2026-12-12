-- Prove2me | solution 1 for FoundationsML.MultiClass.margin_bound_multiclass_v2
-- status  : ACCEPTED   (disprove)
-- author  : @Jie Luo
-- created : 2026-12-12T14:10:53.60656+00:00
-- url     : https://prove2.me/submissions/1af4a47e-9a36-489d-b6f6-694caf0aae6e

import Mathlib
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2
import Definitions.hex_21.hex_dc.Def_FoundationsML_MultiClass_Proj1
import Definitions.hex_5a.hex_e4.Def_FoundationsML_MultiClass_GeneralizationError_v2
import Definitions.hex_9c.hex_12.Def_FoundationsML_MultiClass_EmpiricalMarginLoss_v2
noncomputable section

/-!
A reflected support function. For a fresh uniform p ∈ [0,1], the map
  x ↦ max ((|c|+p*c)/2) (x+p*c)
is convex in (x,c), nondecreasing in x, and positively homogeneous.
A fair sign on c turns its kernel into convolution by uniform noise,
followed by absolute value.
-/

open MeasureTheory Set intervalIntegral
namespace Folded

def step (c x p : ℝ) := max ((|c|+p*c)/2) (x+p*c)

lemma step_nonneg {p : ℝ} (hp : p ∈ Icc 0 1) (c x : ℝ) : 0 ≤ step c x p := by
  apply le_trans _ (le_max_left _ _)
  have h : |p*c| ≤ |c| := by
    rw [abs_mul, abs_of_nonneg hp.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hp.2
  linarith [neg_le_abs (p*c)]

def posOp (c : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ p in (0:ℝ)..1, f (step c x p)
def conv (c : ℝ) (f : ℝ → ℝ) (x : ℝ) := (∫ p in (-1:ℝ)..1, f (x+p*c)) / 2

lemma posOp_cts {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) : Continuous (posOp c f) := by
  unfold posOp step
  fun_prop

lemma conv_cts {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) : Continuous (conv c f) := by
  unfold conv
  fun_prop

lemma conv_even {f : ℝ → ℝ} (he : Function.Even f) (c : ℝ) :
    Function.Even (conv c f) := by
  intro x
  have h := integral_comp_neg (a := -1) (b := 1) (fun p => f (x+p*c))
  simp only [neg_neg] at h
  unfold conv
  rw [← h]
  congr 1
  refine integral_congr (fun p _ => ?_)
  rw [show -x+p*c = -(x+ -p*c) by ring, he]

lemma conv_swap {f : ℝ → ℝ} (hf : Continuous f) (c d : ℝ) :
    conv c (conv d f) = conv d (conv c f) := by
  funext x
  let g := fun p q : ℝ => f (x+p*c+q*d)
  have hgc : Continuous g.uncurry := by unfold g Function.uncurry; fun_prop
  let μ := (volume : Measure ℝ).restrict (Ioc (-1) 1)
  have hi : Integrable g.uncurry (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict]
    apply IntegrableOn.mono_set (hgc.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc))
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hr : ∀ p q : ℝ, x+q*d+p*c = x+p*c+q*d := by intros; ring
  unfold conv
  simp_rw [intervalIntegral.integral_div, integral_of_le (by norm_num : (-1:ℝ) ≤ 1), hr]
  rw [MeasureTheory.integral_integral_swap hi]

lemma folded_aux {f : ℝ → ℝ} (hf : Continuous f) (he : Function.Even f)
    (c x : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    (∫ t in -c..c, f (max ((c+t)/2) (x+t))) = ∫ t in -c..c, f (x+t) := by
  by_cases hcx : c ≤ x
  · apply integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith : -c ≤ c)] at ht
    simp only [max_eq_right (show (c+t)/2 ≤ x+t by linarith [ht.1])]
  let a := c-2*x
  have ha : -c ≤ a := by unfold a; linarith
  have hb : a ≤ c := by unfold a; linarith
  have hleft : (∫ t in -c..a, f (max ((c+t)/2) (x+t))) =
      (∫ t in -c..a, f ((c+t)/2)) := by
    apply integral_congr
    intro t ht
    rw [uIcc_of_le ha] at ht
    simp only [max_eq_left (show x+t ≤ (c+t)/2 by have := ht.2; unfold a at this; linarith)]
  have hright : (∫ t in a..c, f (max ((c+t)/2) (x+t))) = ∫ t in a..c, f (x+t) := by
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hb] at ht
    simp only [max_eq_right (show (c+t)/2 ≤ x+t by have := ht.1; unfold a at this; linarith)]
  have h1 : (∫ t in -c..a, f ((c+t)/2)) = 2 * ∫ u in (0:ℝ)..c-x, f u := by
    rw [integral_comp_add_left (fun y => f (y/2)) c, integral_comp_div f (by norm_num : (2:ℝ) ≠ 0)]
    rw [show (c + -c) / 2 = 0 by ring, show (c+a)/2 = c-x by unfold a; ring, smul_eq_mul]
  have h2 : (∫ t in -c..a, f (x+t)) = 2 * ∫ u in (0:ℝ)..c-x, f u := by
    have h := integral_comp_neg (a := 0) (b := c-x) f
    simp only [show ∀ z, f (-z) = f z from he, neg_zero] at h
    rw [integral_comp_add_left f x, show x + -c = -(c-x) by ring,
      show x+a = c-x by unfold a; ring,
      ← integral_add_adjacent_intervals (hf.intervalIntegrable (-(c-x)) 0)
        (hf.intervalIntegrable 0 (c-x)), ← h, two_mul]
  have hg : Continuous (fun t => f (max ((c+t)/2) (x+t))) := by fun_prop
  have hk : Continuous (fun t => f (x+t)) := by fun_prop
  rw [← integral_add_adjacent_intervals (hg.intervalIntegrable (-c) a) (hg.intervalIntegrable a c),
    ← integral_add_adjacent_intervals (hk.intervalIntegrable (-c) a) (hk.intervalIntegrable a c),
    hleft, hright, h1, h2]

lemma folded_pos {f : ℝ → ℝ} (hf : Continuous f) (he : Function.Even f)
    (c x : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    posOp c f x + posOp (-c) f x = 2 * conv c f x := by
  rcases hc.eq_or_lt with h|h
  · subst c; simp [posOp, conv, step, hx, intervalIntegral.integral_const]; ring
  have g : Continuous (fun p => f (step c x p)) := by unfold step; fun_prop
  have hr : posOp (-c) f x = ∫ p in (-1:ℝ)..0, f (step c x p) := by
    have hh := integral_comp_neg (a := 0) (b := 1) (fun p => f (step c x p))
    simp only [neg_zero] at hh
    rw [← hh]
    unfold posOp
    simp [step]
  rw [hr, posOp, add_comm, integral_add_adjacent_intervals
    (g.intervalIntegrable (-1) 0) (g.intervalIntegrable 0 1), conv, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  unfold step
  rw [abs_of_nonneg hc, integral_comp_mul_right (fun t => f (max ((c+t)/2) (x+t))) h.ne',
    integral_comp_mul_right (fun t => f (x+t)) h.ne', neg_one_mul, one_mul, folded_aux hf he c x hc hx]

lemma folded {f : ℝ → ℝ} (hf : Continuous f) (he : Function.Even f)
    (c x : ℝ) (hx : 0 ≤ x) :
    posOp c f x + posOp (-c) f x = 2 * conv c f x := by
  rcases le_total 0 c with hc|hc
  · exact folded_pos hf he c x hc hx
  have h := folded_pos hf he (-c) x (neg_nonneg.mpr hc) hx
  rw [neg_neg, add_comm] at h
  rw [h]
  have hh := integral_comp_neg (a := -1) (b := 1) (fun p => f (x+p*c))
  simp only [neg_neg] at hh
  unfold conv
  rw [← hh]
  simp

end Folded

open MeasureTheory Set intervalIntegral
namespace Folded

def val : List ℝ → ℝ → ℝ
  | [] => id
  | c::cs => posOp c (val cs)
def avg : List ℝ → ℝ → ℝ
  | [] => (|·|)
  | c::cs => conv c (avg cs)

@[fun_prop] lemma val_cts (l : List ℝ) : Continuous (val l) := by
  induction l with
  | nil => exact continuous_id
  | cons c cs ih => exact posOp_cts ih c
@[fun_prop] lemma avg_cts (l : List ℝ) : Continuous (avg l) := by
  induction l with
  | nil => exact continuous_abs
  | cons c cs ih => exact conv_cts ih c
lemma avg_even (l : List ℝ) : Function.Even (avg l) := by
  induction l with
  | nil => exact abs_neg
  | cons c cs ih => exact conv_even ih c
lemma avg_perm {l l' : List ℝ} (h : l.Perm l') : avg l = avg l' := by
  induction h with
  | nil => rfl
  | cons c h ih => simp only [avg, ih]
  | swap c d cs => exact conv_swap (avg_cts cs) _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma lin_int (a b u v : ℝ) :
    (∫ p in a..b, u + v*p) = (b-a)*u + v*((b^2-a^2)/2) := by
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    ((show Continuous (fun p : ℝ => v*p) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul v (fun p => p), integral_id]

lemma avg_bound (l : List ℝ) {u : ℝ} (hu : 0 < u) (x : ℝ) :
    avg l x ≤ (x^2+u^2+(l.map (·^2)).sum)/(2*u) := by
  induction l generalizing x with
  | nil =>
    simp only [avg, List.map_nil, List.sum_nil, add_zero]
    apply (le_div_iff₀ (by positivity : 0 < 2*u)).mpr
    nlinarith [sq_nonneg (|x|-u), sq_abs x]
  | cons c cs ih =>
    simp only [avg, conv, List.map_cons, List.sum_cons]
    let A := (x^2+u^2+(c^2+(cs.map (·^2)).sum))/(2*u)
    have h : (∫ p in (-1:ℝ)..1, avg cs (x+p*c)) ≤
        ∫ p in (-1:ℝ)..1, A+(x*c/u)*p := by
      apply integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro p hp
      apply (ih _).trans
      have hp2 : p^2 ≤ 1 := by nlinarith [hp.1, hp.2]
      unfold A
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hp2 (sq_nonneg c)]
    rw [lin_int] at h
    change _ ≤ A
    linarith

lemma val_nonneg (l : List ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ val l x := by
  induction l generalizing x with
  | nil => exact hx
  | cons c cs ih =>
    exact intervalIntegral.integral_nonneg zero_le_one (fun _ hp => ih (step_nonneg hp c x))

lemma val_lower (l : List ℝ) (x : ℝ) : x+l.sum/2 ≤ val l x := by
  induction l generalizing x with
  | nil => simp [val]
  | cons c cs ih =>
    rw [List.sum_cons, val, posOp]
    have h : (∫ p in (0:ℝ)..1, (x+cs.sum/2)+c*p) ≤
        ∫ p in (0:ℝ)..1, val cs (step c x p) := by
      apply integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by unfold step; fun_prop) _ _)
      intro p _
      apply le_trans _ (ih _)
      unfold step
      linarith [le_max_right ((|c|+p*c)/2) (x+p*c)]
    rw [lin_int] at h
    linarith

variable {I : Type*}

lemma val_subadd (l : List I) (a b : I → ℝ) {x y z : ℝ} (h : z ≤ x+y) :
    val (l.map (fun i => a i+b i)) z ≤ val (l.map a) x + val (l.map b) y := by
  induction l generalizing x y z with
  | nil => exact h
  | cons i l ih =>
    simp only [List.map_cons, val, posOp]
    rw [← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by unfold step; fun_prop) _ _)
      (Continuous.intervalIntegrable (by unfold step; fun_prop) _ _)]
    apply integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by unfold step; fun_prop) _ _)
      (Continuous.intervalIntegrable (by unfold step; fun_prop) _ _)
    intro p _
    apply ih
    unfold step
    apply max_le
    · apply le_trans _ (add_le_add (le_max_left _ _) (le_max_left _ _))
      linarith [abs_add_le (a i) (b i)]
    · apply le_trans _ (add_le_add (le_max_right _ _) (le_max_right _ _))
      linarith

lemma val_hom (l : List I) (a : I → ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    val (l.map (fun i => r*a i)) (r*x) = r*val (l.map a) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, val, posOp]
    rw [← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro p _
    have he : step (r*a i) (r*x) p = r*step (a i) x p := by
      unfold step
      rw [abs_mul, abs_of_pos hr, mul_max_of_nonneg _ _ hr.le]
      congr 1 <;> ring
    simp only [he, ih]

end Folded

open MeasureTheory Set intervalIntegral
namespace Folded

variable {I Ω : Type*} [Fintype Ω]
lemma avg_neg_head (l : List ℝ) (c : ℝ) : avg (-c::l) = avg (c::l) := by
  funext x
  have hh := integral_comp_neg (a := -1) (b := 1) (fun p => avg l (x+p*c))
  simp only [neg_neg] at hh
  simp only [avg, conv]
  rw [← hh]
  simp

lemma sign_sum (l : List I) (hl : l.Nodup) (c : Ω → I → ℝ) (x : Ω → ℝ)
    (hx : ∀ σ, 0 ≤ x σ)
    (h : ∀ i ∈ l, ∃ e : Ω ≃ Ω, ∀ σ,
      x (e σ) = x σ ∧ c (e σ) i = -c σ i ∧ ∀ j ≠ i, c (e σ) j = c σ j) :
    (∑ σ, val (l.map (c σ)) (x σ)) = ∑ σ, avg (l.map (c σ)) (x σ) := by
  induction l generalizing x with
  | nil => simp [val, avg, abs_of_nonneg (hx _)]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    let z := fun σ p => step (c σ i) (x σ) p
    have hv : ∀ σ ∈ Finset.univ,
        IntervalIntegrable (fun p => val (l.map (c σ)) (z σ p)) volume 0 1 := by
      exact fun _ _ => Continuous.intervalIntegrable (by unfold z step; fun_prop) _ _
    have ha : ∀ σ ∈ Finset.univ,
        IntervalIntegrable (fun p => avg (l.map (c σ)) (z σ p)) volume 0 1 := by
      exact fun _ _ => Continuous.intervalIntegrable (by unfold z step; fun_prop) _ _
    let F := fun σ => posOp (c σ i) (avg (l.map (c σ))) (x σ)
    have hh : (∑ σ, val ((i::l).map (c σ)) (x σ)) = ∑ σ, F σ := by
      simp only [List.map_cons, val, F, posOp]
      rw [← intervalIntegral.integral_finsetSum hv, ← intervalIntegral.integral_finsetSum ha]
      apply integral_congr
      intro p hp
      rw [uIcc_of_le zero_le_one] at hp
      apply ih hl _ (fun σ => step_nonneg hp _ _)
      intro j hj
      obtain ⟨e, he⟩ := h j (by simp [hj])
      refine ⟨e, fun σ => ⟨?_, (he σ).2⟩⟩
      rw [(he σ).1, (he σ).2.2 i (by rintro rfl; contradiction)]
    obtain ⟨e, he⟩ := h i (by simp)
    rw [hh]
    apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    rw [two_mul]
    conv_lhs => lhs; rw [← Equiv.sum_comp e F]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    have ht : l.map (c (e σ)) = l.map (c σ) :=
      List.map_congr_left fun j hj => (he σ).2.2 j (by rintro rfl; contradiction)
    unfold F
    rw [ht, (he σ).1, (he σ).2.1, add_comm, folded (avg_cts _) (avg_even _) _ _ (hx σ)]
    rfl
end Folded

open MeasureTheory Set intervalIntegral
namespace Folded

variable {I : Type*} [LinearOrder I]

def N (a : I →₀ ℝ) := val ((a.support.sort (· ≥ ·)).map a) 0

def G (I : Type*) [LinearOrder I] : Set (I → ℝ) :=
  {g | ∀ a : I →₀ ℝ, Finsupp.linearCombination ℝ g a ≤ N a}

lemma val_filter (l : List I) (a : I →₀ ℝ) {x : ℝ} (hx : 0 ≤ x) :
    val ((l.filter (fun i => decide (i ∈ a.support))).map a) x = val (l.map a) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    by_cases h : i ∈ a.support
    · simp only [List.filter_cons, h, decide_true, ↓reduceIte, List.map_cons, val, posOp]
      apply integral_congr
      intro p hp
      rw [uIcc_of_le zero_le_one] at hp
      exact ih (step_nonneg hp _ _)
    · have h0 := Finsupp.notMem_support_iff.mp h
      simpa [h0, val, posOp, step, hx, intervalIntegral.integral_const] using ih hx

lemma N_pad (a : I →₀ ℝ) (s : Finset I) (hs : a.support ⊆ s) :
    N a = val ((s.sort (· ≥ ·)).map a) 0 := by
  let l := (s.sort (· ≥ ·)).filter (fun i => decide (i ∈ a.support))
  have hnd : l.Nodup := (s.sort_nodup (· ≥ ·)).filter _
  have hsorted : l.Pairwise (· ≥ ·) := (s.pairwise_sort (· ≥ ·)).filter _
  have he : l.toFinset = a.support := by
    ext i
    simp [l]
    exact fun h => hs (Finsupp.mem_support_iff.mpr h)
  have H := (List.toFinset_sort (· ≥ ·) hnd).mpr hsorted
  rw [he] at H
  rw [N, H]
  exact val_filter _ _ le_rfl

lemma N_zero : N (0 : I →₀ ℝ) = 0 := by simp [N, val]
lemma N_nonneg (a : I →₀ ℝ) : 0 ≤ N a := val_nonneg _ le_rfl

lemma N_add (a b : I →₀ ℝ) : N (a+b) ≤ N a + N b := by
  rw [N_pad (a+b) _ Finsupp.support_add,
    N_pad a (a.support ∪ b.support) Finset.subset_union_left,
    N_pad b (a.support ∪ b.support) Finset.subset_union_right]
  exact val_subadd _ a b (by norm_num : (0:ℝ) ≤ 0+0)

lemma N_hom (r : ℝ) (hr : 0 < r) (a : I →₀ ℝ) : N (r • a) = r*N a := by
  rw [N_pad _ _ Finsupp.support_smul, N]
  simpa only [mul_zero, Finsupp.coe_smul, Pi.smul_def, smul_eq_mul] using val_hom (a.support.sort (· ≥ ·)) a hr 0

lemma zero_mem : (0 : I → ℝ) ∈ G I := by
  intro a
  rw [Finsupp.linearCombination_zero_apply]
  exact N_nonneg _

lemma attained (a : I →₀ ℝ) : ∃ g ∈ G I, Finsupp.linearCombination ℝ g a = N a := by
  by_cases ha : a = 0
  · exact ⟨0, zero_mem, by simp [ha, N_zero]⟩
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp ha
  change a i ≠ 0 at hi
  let L : (I →₀ ℝ) →ₗ[ℝ] ℝ := (N a / a i) • Finsupp.lapply i
  have hL : L a = N a := by
    change (N a / a i)*a i = N a
    exact div_mul_cancel₀ _ hi
  let f := L.toPMap (Submodule.span ℝ {a})
  have hf : ∀ y : f.domain, f y ≤ N (y : I →₀ ℝ) := by
    rintro ⟨y, hy⟩
    change y ∈ Submodule.span ℝ {a} at hy
    change L y ≤ N y
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul, hL, smul_eq_mul]
    rcases lt_or_ge 0 r with hr|hr
    · exact (N_hom _ hr a).ge
    exact (mul_nonpos_of_nonpos_of_nonneg hr (N_nonneg a)).trans (N_nonneg _)
  obtain ⟨F, hF, hF'⟩ := exists_extension_of_le_sublinear f N N_hom N_add hf
  let g := fun i => F (Finsupp.single i 1)
  have hg : Finsupp.linearCombination ℝ g = F := by
    apply Finsupp.lhom_ext
    intro i r
    rw [Finsupp.linearCombination_single]
    unfold g
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨g, ?_, ?_⟩
  · intro y
    rw [hg]; exact hF' _
  rw [hg]
  exact (hF ⟨a, Submodule.subset_span (Set.mem_singleton _)⟩).trans hL

lemma N_single (i : I) (c : ℝ) : N (Finsupp.single i c) ≤ |c| := by
  rw [N_pad _ _ Finsupp.support_single_subset]
  simp only [Finset.sort_singleton, List.map_cons, List.map_nil, Finsupp.single_eq_same, val, posOp, id_eq]
  have h : (∫ p in (0:ℝ)..1, step c 0 p) ≤ ∫ _ in (0:ℝ)..1, |c| := by
    apply integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by unfold step; fun_prop) _ _)
      (continuous_const.intervalIntegrable _ _)
    intro p hp
    have hh : p*c ≤ |c| := by
      apply le_trans (le_abs_self _)
      rw [abs_mul, abs_of_nonneg hp.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hp.2
    unfold step
    apply max_le <;> linarith
  simpa using h

lemma G_bdd {g : I → ℝ} (hg : g ∈ G I) (i : I) : |g i| ≤ 1 := by
  have hp := (hg _).trans (N_single i 1)
  have hn := (hg _).trans (N_single i (-1))
  simp only [Finsupp.linearCombination_single, smul_eq_mul, one_mul, neg_mul, abs_neg, abs_one] at hp hn
  exact abs_le.mpr ⟨by linarith, hp⟩

def threshold (t i : I) : ℝ := if i < t then 1/2 else 0

lemma threshold_aux (a : I →₀ ℝ) (t : I) (l : List I) (hl : l.Pairwise (· ≥ ·))
    {x : ℝ} (hx : 0 ≤ x) :
    (l.map fun i => a i * threshold t i).sum ≤ val (l.map a) x := by
  induction l generalizing x with
  | nil => exact hx
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.pairwise_cons.mp hl
    by_cases h : i < t
    · have he : (i::l).map (fun j => a j * threshold t j) =
          ((i::l).map a).map (· * (1/2)) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro j hj
        have hjt : j < t := by
          rcases List.mem_cons.mp hj with rfl|hj
          · exact h
          exact lt_of_le_of_lt (hi j hj) h
        simp [threshold, hjt]
      rw [he, List.map_map]
      simp only [Function.comp_def, List.sum_map_mul_right]
      linarith [val_lower ((i::l).map a) x]
    · simp only [List.map_cons, List.sum_cons, threshold, if_neg h, mul_zero, zero_add, val, posOp]
      let C := (l.map fun j => a j * threshold t j).sum
      have hh : (∫ _ in (0:ℝ)..1, C) ≤ ∫ p in (0:ℝ)..1, val (l.map a) (step (a i) x p) := by
        apply integral_mono_on zero_le_one (continuous_const.intervalIntegrable _ _)
          (Continuous.intervalIntegrable (by unfold step; fun_prop) _ _)
        exact fun _ hp => ih hl (step_nonneg hp _ _)
      simpa [C, threshold] using hh

lemma threshold_mem (t : I) : threshold t ∈ G I := by
  intro a
  have hh := threshold_aux a t _ (a.support.pairwise_sort (· ≥ ·)) (x := 0) le_rfl
  rw [← List.sum_toFinset _ (a.support.sort_nodup _), Finset.sort_toFinset] at hh
  exact hh

end Folded

open MeasureTheory Set FoundationsML.MultiClass
namespace Folded
variable {I : Type*} [LinearOrder I] {m : ℕ}

def sg (b : Bool) : ℝ := if b then 1 else -1
@[simp] lemma sg_neg (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]
@[simp] lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> norm_num [sg]
def flip (p : Fin m → Prop) [DecidablePred p] : Equiv.Perm (Fin m → Bool) :=
  Function.Involutive.toPerm (fun σ i => if p i then !(σ i) else σ i)
    (by intro σ; ext i; by_cases h : p i <;> simp [h])
lemma flip_apply (p : Fin m → Prop) [DecidablePred p] (σ : Fin m → Bool) (i : Fin m) :
    flip p σ i = if p i then !(σ i) else σ i := rfl

def wt (S : Fin m → I) (σ : Fin m → Bool) :=
  ∑ i, Finsupp.single (S i) (sg (σ i))
def labels (S : Fin m → I) := (Finset.univ.image S).sort (· ≥ ·)

lemma wt_apply (S : Fin m → I) (σ : Fin m → Bool) (x : I) :
    wt S σ x = ∑ i, if S i = x then sg (σ i) else 0 := by
  simp [wt, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma wt_supp (S : Fin m → I) (σ : Fin m → Bool) :
    (wt S σ).support ⊆ Finset.univ.image S := by
  intro x hx
  by_contra h
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at h
  exact Finsupp.mem_support_iff.mp hx (by simp [wt_apply, h])

lemma labels_nd (S : Fin m → I) : (labels S).Nodup := Finset.sort_nodup _ _
@[simp] lemma mem_labels {S : Fin m → I} {x : I} :
    x ∈ labels S ↔ ∃ i, S i = x := by simp [labels]

lemma erc_formula (S : Fin m → I) :
    EmpiricalRademacherComplexity (G I) S =
      1/(2:ℝ)^m * (1/(m:ℝ) * ∑ σ, avg ((labels S).map (wt S σ)) 0) := by
  have hh : (∑ σ, val ((labels S).map (wt S σ)) 0) =
      ∑ σ, avg ((labels S).map (wt S σ)) 0 := by
    apply sign_sum _ (labels_nd S) (fun σ => (wt S σ : I → ℝ)) (fun _ => 0) (fun _ => le_rfl)
    intro x _
    refine ⟨flip (fun i => S i = x), fun σ => ⟨rfl, ?_, ?_⟩⟩
    · simp only [wt_apply, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : S i = x <;> simp [flip_apply, h]
    · intro y hy
      simp only [wt_apply]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : S i = y <;> simp [flip_apply, h, hy]
  rw [EmpiricalRademacherComplexity, ← hh]
  conv_rhs => rhs; rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  change _ = 1/(m : ℝ)*val (((Finset.univ.image S).sort (· ≥ ·)).map (wt S σ)) 0
  rw [← N_pad _ _ (wt_supp S σ)]
  apply IsGreatest.csSup_eq
  have he (g : I → ℝ) : Finsupp.linearCombination ℝ g (wt S σ) =
      ∑ i, (if σ i then (1:ℝ) else -1) * g (S i) := by
    simp [wt, map_sum, sg, Finsupp.linearCombination_single]
  constructor
  · obtain ⟨g, hg, heq⟩ := attained (wt S σ)
    exact ⟨g, hg, by rw [← heq, he]⟩
  · rintro _ ⟨g, hg, rfl⟩
    dsimp only
    rw [← he]
    exact mul_le_mul_of_nonneg_left (hg _) (by positivity)

lemma erc_same [Nonempty I] (S T : Fin m → I) (h : ∀ i j, S i = S j ↔ T i = T j) :
    EmpiricalRademacherComplexity (G I) S = EmpiricalRademacherComplexity (G I) T := by
  obtain ⟨f,hf⟩ := (Function.factorsThrough_iff T (f := S)).mp
    (fun i j => (h i j).mp)
  have hp : ((labels S).map f).Perm (labels T) := by
    have hd : ((labels S).map f).Nodup := by
      apply (labels_nd S).map_on
      intro x hx y hy he
      obtain ⟨i, rfl⟩ := mem_labels.mp hx
      obtain ⟨j, rfl⟩ := mem_labels.mp hy
      exact (h i j).mpr (by rw [hf]; exact he)
    apply (List.perm_ext_iff_of_nodup hd (labels_nd T)).mpr
    intro y
    simp only [List.mem_map, mem_labels]
    constructor
    · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by rw [hf]; rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨S i, ⟨i, rfl⟩, by rw [hf]; rfl⟩
  rw [erc_formula, erc_formula]
  congr 2
  apply Finset.sum_congr rfl
  intro σ _
  rw [← avg_perm (hp.map (wt T σ)), List.map_map]
  have he : (labels S).map (wt S σ) = (labels S).map (wt T σ ∘ f) := by
    apply List.map_congr_left
    intro x hx
    obtain ⟨j, rfl⟩ := mem_labels.mp hx
    simp only [Function.comp_apply, wt_apply]
    have ht : f (S j) = T j := by rw [hf]; rfl
    simp only [h, ht]
  rw [he]

lemma erc_meas [Nonempty I] [MeasurableSpace I] (e : I → ℝ) (he : Function.Injective e)
    (hm : Measurable e) (n : ℕ) :
    Measurable (fun S : Fin n → I => EmpiricalRademacherComplexity (G I) S) := by
  let pat := fun (S : Fin n → I) i j => decide (e (S i) = e (S j))
  have hp : Measurable pat := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    have hx (k : Fin n) : Measurable (fun S : Fin n → I => e (S k)) := hm.comp (measurable_pi_apply k)
    have hh := measurableSet_eq_fun (hx i) (hx j)
    simpa [pat, Function.comp_def, Set.piecewise, decide_eq_true_eq] using
      (Measurable.ite hh (measurable_const (a := true)) (measurable_const (a := false)))
  have hf : Function.FactorsThrough
      (fun S : Fin n → I => EmpiricalRademacherComplexity (G I) S) pat := by
    intro S T h
    apply erc_same
    intro i j
    simpa [pat, he.eq_iff] using congrFun (congrFun h i) j
  obtain ⟨F,hF⟩ := (Function.factorsThrough_iff _).mp hf
  rw [hF]
  exact (measurable_of_countable F).comp hp
end Folded

open MeasureTheory Set FoundationsML.MultiClass
namespace Folded
variable {I : Type*} [LinearOrder I] {m : ℕ}

lemma cross {i j : Fin m} (h : i ≠ j) :
    (∑ σ : Fin m → Bool, sg (σ i) * sg (σ j)) = 0 := by
  let f := fun σ : Fin m → Bool => sg (σ i)*sg (σ j)
  have he := Equiv.sum_comp (flip (· = j)) f
  simp only [f, flip_apply, h, ↓reduceIte, sg_neg, mul_neg, Finset.sum_neg_distrib] at he
  linarith

lemma wt_sq (S : Fin m → I) (σ : Fin m → Bool) :
    (((labels S).map (wt S σ)).map (·^2)).sum = ∑ i, sg (σ i) * wt S σ (S i) := by
  rw [List.map_map, ← List.sum_toFinset _ (labels_nd S)]
  let a := wt S σ
  have he : Finsupp.linearCombination ℝ a a = ∑ i, sg (σ i)*a (S i) := by
    change Finsupp.linearCombination ℝ a (∑ i, Finsupp.single (S i) (sg (σ i))) = _
    simp [map_sum, Finsupp.linearCombination_single]
  change _ = ∑ i, sg (σ i)*a (S i)
  rw [← he, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (wt_supp S σ) _
    (by simp)]
  simp [labels, a, sq]

lemma wt_total (S : Fin m → I) :
    (∑ σ, (((labels S).map (wt S σ)).map (·^2)).sum) = (2:ℝ)^m*m := by
  simp_rw [wt_sq]
  rw [Finset.sum_comm]
  have hh (i : Fin m) : (∑ σ, sg (σ i)*wt S σ (S i)) = (2:ℝ)^m := by
    simp_rw [wt_apply, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · simp
    · intro j _ h
      by_cases hs : S j = S i
      · simpa only [hs, if_true] using cross h.symm
      simp [hs]
    · simp
  simp [hh, mul_comm]

lemma erc_bound (S : Fin m → I) (hm : 0 < m) (u : ℝ) (hu : 0 < u) :
    EmpiricalRademacherComplexity (G I) S ≤ (u^2+m)/(2*u*m) := by
  rw [erc_formula]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun σ _ => avg_bound ((labels S).map (wt S σ)) hu 0))
      (by positivity : (0:ℝ) ≤ 1/m)) (by positivity : (0:ℝ) ≤ 1/2^m))
  rw [← Finset.sum_div, Finset.sum_add_distrib, wt_total]
  simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  apply le_of_eq
  field_simp
end Folded

/- The well-ordered probability space below is adapted from the accepted proof by
Nickrobbins95 on Prove2Me, submission e7553b08-c5aa-4c2d-8e01-88f252277d67, Apache-2.0. -/
open MeasureTheory

set_option autoImplicit false

namespace Folded.Ex

open Cardinal Set

/-- A subset of `[0,1]` of positive outer measure whose every subset of smaller cardinality is
Lebesgue-null (take one of least cardinality). -/
theorem exists_minA : ∃ A : Set ℝ, A ⊆ Icc 0 1 ∧ volume A ≠ 0 ∧
    ∀ B ⊆ A, #B < #A → volume B = 0 := by
  let Q : Set Cardinal.{0} := {κ | ∃ A : Set ℝ, A ⊆ Icc 0 1 ∧ volume A ≠ 0 ∧ #A = κ}
  have hQ : Q.Nonempty := ⟨_, Icc 0 1, subset_rfl, by simp, rfl⟩
  obtain ⟨κ, ⟨A, hA1, hA2, rfl⟩, hmin⟩ := wellFounded_lt.has_min Q hQ
  refine ⟨A, hA1, hA2, fun B hB hlt => ?_⟩
  by_contra h
  exact hmin _ ⟨B, hB.trans hA1, h, rfl⟩ hlt

noncomputable def A : Set ℝ := Classical.choose exists_minA

theorem A_sub : A ⊆ Icc 0 1 := (Classical.choose_spec exists_minA).1
theorem A_pos : volume A ≠ 0 := (Classical.choose_spec exists_minA).2.1
theorem A_min : ∀ B ⊆ A, #B < #A → volume B = 0 := (Classical.choose_spec exists_minA).2.2

theorem A_fin : volume A ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (measure_mono A_sub)

theorem A_inf : ℵ₀ ≤ #A := by
  rw [Cardinal.aleph0_le_mk_iff, Set.infinite_coe_iff]
  intro hfin
  exact A_pos (hfin.measure_zero volume)

/-- The sample space: the initial well-order of cardinality `#A`. -/
abbrev X : Type := (#A).ord.ToType

theorem mk_X : #X = #A := Cardinal.mk_ord_toType _

noncomputable def e0 : X ≃ A := Classical.choice (Cardinal.eq.1 mk_X)

noncomputable def e (x : X) : ℝ := (e0 x : ℝ)

theorem e_inj : Function.Injective e := fun _ _ h => e0.injective (Subtype.ext h)

theorem e_range : range e = A := by
  ext r
  constructor
  · rintro ⟨x, rfl⟩
    exact (e0 x).2
  · intro hr
    exact ⟨e0.symm ⟨r, hr⟩, by simp [e]⟩

theorem mk_Iio_lt' (z : X) : #(Iio z) < #A := by
  simpa using Cardinal.mk_Iio_lt (α := (#A).ord.ToType) z (by simp)

/-- The outer measure pulled back from Lebesgue outer measure along `e`. -/
noncomputable def ν : OuterMeasure X := OuterMeasure.comap e (volume : Measure ℝ).toOuterMeasure

theorem ν_apply (s : Set X) : ν s = volume (e '' s) := by
  simp [ν, OuterMeasure.comap_apply]

noncomputable instance instMS : MeasurableSpace X := ν.caratheodory

theorem meas_of_null {s : Set X} (hs : ν s = 0) : MeasurableSet s := by
  rw [OuterMeasure.isCaratheodory_iff_le]
  intro t
  have h1 : ν (t ∩ s) = 0 := le_antisymm (hs ▸ measure_mono inter_subset_right) bot_le
  rw [h1, zero_add]
  exact measure_mono sdiff_subset

theorem meas_preimage {B : Set ℝ} (hB : MeasurableSet B) : MeasurableSet (e ⁻¹' B) := by
  rw [OuterMeasure.isCaratheodory_iff_le]
  intro t
  rw [ν_apply, ν_apply, ν_apply, Set.image_inter_preimage, Set.image_sdiff_preimage,
    measure_inter_add_sdiff _ hB]

theorem e_meas : Measurable e := fun _ hB => meas_preimage hB

theorem ν_Iio (z : X) : ν (Iio z) = 0 := by
  rw [ν_apply]
  apply A_min
  · rintro r ⟨x, _, rfl⟩; exact (e0 x).2
  · exact (Cardinal.mk_image_le).trans_lt (mk_Iio_lt' z)

theorem meas_Iio (z : X) : MeasurableSet (Iio z) := meas_of_null (ν_Iio z)

theorem exists_gt (z : X) : ∃ a : X, z < a := by
  by_contra h
  push Not at h
  have hsub : (univ : Set X) ⊆ insert z (Iio z) := by
    intro x _
    rcases (h x).lt_or_eq with hx | hx
    · exact Or.inr hx
    · exact Or.inl hx
  have h1 : #(univ : Set X) ≤ #(Iio z) + 1 :=
    (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_insert_le)
  have h2 : #(Iio z) + 1 < #A :=
    Cardinal.add_lt_of_lt A_inf (mk_Iio_lt' z) (Cardinal.one_lt_aleph0.trans_le A_inf)
  rw [Cardinal.mk_univ, mk_X] at h1
  exact lt_irrefl _ (h1.trans_lt h2)

noncomputable def P0 : Measure X := ν.toMeasure le_rfl

theorem P0_univ : P0 univ = volume A := by
  rw [P0, toMeasure_apply _ _ MeasurableSet.univ, ν_apply, image_univ, e_range]

theorem P0_Iio (z : X) : P0 (Iio z) = 0 := by
  rw [P0, toMeasure_apply _ _ (meas_Iio z), ν_Iio]

noncomputable def P : Measure X := (volume A)⁻¹ • P0

instance P_prob : IsProbabilityMeasure P := by
  constructor
  rw [P, Measure.smul_apply, P0_univ, smul_eq_mul, ENNReal.inv_mul_cancel A_pos A_fin]

theorem P_Iio (z : X) : P (Iio z) = 0 := by
  rw [P, Measure.smul_apply, P0_Iio, smul_zero]
end Folded.Ex

open MeasureTheory Set FoundationsML.MultiClass
namespace Folded

variable {I : Type*} [LinearOrder I] [Nonempty I] {m : ℕ}

lemma choose_desc (p : Fin m → I → Prop) (hp : ∀ i j, ∃ x, j < x ∧ p i x) :
    ∃ S : Fin m → I, StrictAnti S ∧ ∀ i, p i (S i) := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨T, ht, hp'⟩ := ih (fun i => p i.succ) (fun i => hp i.succ)
    obtain ⟨b, hb⟩ := (finite_range T).bddAbove
    obtain ⟨x, hx, hp0⟩ := hp 0 b
    refine ⟨Fin.cons x T, ?_, ?_⟩
    · intro i j h
      cases j using Fin.cases with
      | zero => exact False.elim (Fin.not_lt_zero _ h)
      | succ j =>
        cases i using Fin.cases with
        | zero => simpa using (hb (mem_range_self j)).trans_lt hx
        | succ i => simpa using ht (Fin.succ_lt_succ_iff.mp h)
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hp0
      | succ i => simpa using hp' i

omit [Nonempty I] in
lemma desc_eq (S : Fin m → I) (h : StrictAnti S) (σ : Fin m → Bool) :
    N (wt S σ) = val ((List.finRange m).map (fun i => sg (σ i))) 0 := by
  let l := (List.finRange m).map S
  have hnd := (List.nodup_finRange m).map h.injective
  have hp : l.Pairwise (· ≥ ·) := List.pairwise_map.mpr
      ((List.pairwise_lt_finRange m).imp fun hij => (h hij).le)
  have he := (List.toFinset_sort (· ≥ ·) hnd).mpr hp
  have hl : ((List.finRange m).map S).toFinset = Finset.univ.image S := by ext; simp
  rw [hl] at he
  rw [N_pad _ _ (wt_supp S σ), he, List.map_map]
  have hw : (wt S σ ∘ S) = fun i => sg (σ i) := by
    funext i
    simp [wt_apply, h.injective.eq_iff]
  rw [hw]

lemma sg_zero (i : Fin m) : (∑ σ : Fin m → Bool, sg (σ i)) = 0 := by
  have he := Equiv.sum_comp (flip (· = i)) (fun σ => sg (σ i))
  simp only [flip_apply, ↓reduceIte, sg_neg, Finset.sum_neg_distrib] at he
  linarith

lemma no_gap {g : I → ℝ} (hg : g ∈ G I) {a d : ℝ} (hd : 0 < d)
    (hunb : ∀ b : Bool, ∀ z, ∃ x, z < x ∧ sg b*a + d ≤ sg b*g x) : False := by
  let u := 1 / d
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (u^2)
  let l := List.finRange n
  let c := fun (σ : Fin n → Bool) i => sg (σ i)
  have hh : (∑ σ, val (l.map (c σ)) 0) = ∑ σ, avg (l.map (c σ)) 0 := by
    apply sign_sum _ (List.nodup_finRange _) c (fun _ => 0) (fun _ => le_rfl)
    intro i _
    exact ⟨flip (· = i), fun σ => by simp [c, flip_apply]; intros; simp_all⟩
  have hsg (σ : Fin n → Bool) : (∑ i, (sg (σ i)*a + d)) ≤ val (l.map (c σ)) 0 := by
    obtain ⟨S, hS, hs⟩ := choose_desc (m := n) (fun i x => sg (σ i)*a+d ≤ sg (σ i)*g x)
      (fun i => hunb (σ i))
    change _ ≤ val ((List.finRange n).map (fun i => sg (σ i))) 0
    rw [← desc_eq S hS σ]
    apply le_trans _ (hg _)
    simp only [wt, map_sum, Finsupp.linearCombination_single, smul_eq_mul]
    exact Finset.sum_le_sum (fun i _ => hs i)
  have ha (σ : Fin n → Bool) : avg (l.map (c σ)) 0 ≤ (u^2+n)/(2*u) := by
    apply (avg_bound _ hu _).trans
    have hsq : ∀ i, sg (σ i)^2 = 1 := by intro i; simp [sq]
    simp [List.map_map, Function.comp_def, c, hsq, List.map_const', List.sum_replicate, l]
  have htot := (Finset.sum_le_sum (s := Finset.univ) (fun σ _ => hsg σ)).trans
    (hh.le.trans (Finset.sum_le_sum (fun σ _ => ha σ)))
  rw [Finset.sum_comm] at htot
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, sg_zero, zero_mul, zero_add,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin] at htot
  rw [mul_assoc, mul_left_comm] at htot
  have hc : 0 < (Fintype.card (Fin n → Bool) : ℝ) := by positivity
  have hbad := (le_div_iff₀ (by positivity : 0 < 2*u)).mp (le_of_mul_le_mul_left htot hc)
  have hu' : d*u = 1 := by unfold u; field_simp
  nlinarith [congrArg (fun x : ℝ => n*x) hu']

end Folded


open MeasureTheory Set FoundationsML.MultiClass
namespace Folded.Ex

instance X_nonempty : Nonempty X := by
  by_contra h
  have he : (univ : Set X) = ∅ := Set.eq_empty_of_forall_notMem (fun x _ => h ⟨x⟩)
  have hu := P0_univ
  rw [he, measure_empty] at hu
  exact A_pos hu.symm

lemma cofinal {s : Set X} (hs : ν s ≠ 0) (z : X) : ∃ x, z < x ∧ x ∈ s := by
  by_contra! h
  obtain ⟨a, ha⟩ := exists_gt z
  have hh : s ⊆ Iio a := fun x hx =>
    lt_of_le_of_lt (le_of_not_gt (fun h' => h x h' hx)) ha
  exact hs (measure_mono_null hh (ν_Iio a))

lemma G_meas {g : X → ℝ} (hg : g ∈ G X) : Measurable g := by
  apply measurable_of_Ioi
  intro a
  by_contra h
  have hlo : ν ((g ⁻¹' Ioi a)ᶜ) ≠ 0 := by
    intro he
    exact h (by simpa using (meas_of_null he).compl)
  have hhi : ∃ n : ℕ, ν (g ⁻¹' Ioi (a + 1/((n:ℝ)+1))) ≠ 0 := by
    by_contra! he
    apply h
    apply meas_of_null
    apply measure_mono_null _ (measure_iUnion_null he)
    intro x hx
    change a < g x at hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    exact mem_iUnion.mpr ⟨n, by change a + _ < g x; linarith⟩
  obtain ⟨n, hn⟩ := hhi
  let d := 1/((n:ℝ)+1)/2
  apply no_gap hg (a := a+d) (d := d) (by unfold d; positivity)
  intro b z
  cases b with
  | false =>
    obtain ⟨x, hx, h⟩ := cofinal hlo z
    change ¬a < g x at h
    exact ⟨x,hx, by simp [sg]; linarith⟩
  | true =>
    obtain ⟨x, hx, h⟩ := cofinal hn z
    change a+_ < g x at h
    exact ⟨x,hx, by simp only [sg, if_true, one_mul, d]; linarith⟩

def score (g : X → ℝ) (z : X × Fin 2) := if z.2 = 0 then g z.1 else 0

def H : Set (X × Fin 2 → ℝ) := score '' G X

lemma proj : Proj1 H = G X := by
  ext g
  constructor
  · rintro ⟨_,⟨f,hf,rfl⟩, y, rfl⟩
    by_cases h : y = 0
    · simpa [score, h] using hf
    · simpa [score, h, Pi.zero_def] using (zero_mem (I := X))
  · intro hg
    exact ⟨score g, ⟨g,hg,rfl⟩, 0, by simp [score]⟩

lemma H_bdd : ∃ M : ℝ, ∀ h ∈ H, ∀ z, |h z| ≤ M := by
  refine ⟨1, ?_⟩
  rintro _ ⟨g,hg,rfl⟩ z
  unfold score
  split
  · exact G_bdd hg _
  · norm_num

lemma H_meas : ∀ h ∈ H, ∀ y : Fin 2, Measurable (fun x => h (x,y)) := by
  rintro _ ⟨g,hg,rfl⟩ y
  by_cases h : y = 0
  · simpa [score,h] using G_meas hg
  · simp [score,h]

lemma margin (g : X → ℝ) (x : X) : MarginFunction (score g) x 0 = g x := by
  have he : {y : Fin 2 | y ≠ 0} = {1} := by ext y; fin_cases y <;> simp
  simp [MarginFunction, he, score]

lemma risk (t : X) :
    GeneralizationError P (fun _ => 0) (score (threshold t)) = 1 := by
  have he : {x | MarginFunction (score (threshold t)) x 0 ≤ 0} = (Iio t)ᶜ := by
    ext x
    by_cases h : x < t <;> simp [h, margin, threshold] <;> norm_num <;> order
  unfold GeneralizationError
  rw [he, measure_compl (meas_Iio t) (measure_ne_top _ _), P_Iio, measure_univ]
  simp

lemma loss {m : ℕ} (S : Fin m → X) {t : X} (ht : ∀ i, S i < t) :
    EmpiricalMarginLoss (1/2) S (fun _ => 0) (score (threshold t)) = 0 := by
  simp [EmpiricalMarginLoss, margin, MarginLossFunction, threshold, ht]
end Folded.Ex

open MeasureTheory Set FoundationsML.MultiClass
namespace Folded.Ex

lemma bound (m : ℕ) (hm : 0 < m) (hn : (m : ℝ) = 4096) :
    RademacherComplexity P (Proj1 H) m ≤ 1/64 := by
  rw [proj, RademacherComplexity]
  let μ := Measure.pi (fun _ : Fin m => P)
  let f := fun S : Fin m → X => EmpiricalRademacherComplexity (G X) S
  by_cases hi : Integrable f μ
  · have hb : ∀ S, f S ≤ 1/64 := by
      intro S
      apply (erc_bound S hm 64 (by norm_num)).trans
      rw [hn]
      norm_num
    have hh := integral_mono hi (integrable_const (1/64 : ℝ)) hb
    simpa [μ, f] using hh
  rw [integral_undef hi]
  norm_num

lemma fails (m : ℕ) (hm : 0 < m) (hn : (m : ℝ) = 4096) :
    ¬(1 - 1/2 : ℝ) ≤ (Measure.pi (fun _ : Fin m => P)
      {S : Fin m → X | ∀ h ∈ H, GeneralizationError P (fun _ => 0) h ≤
        EmpiricalMarginLoss (1/2) S (fun _ => 0) h +
        (4 * ((2 : ℕ) : ℝ) / (1/2)) * RademacherComplexity P (Proj1 H) m +
          Real.sqrt (Real.log (1 / (1/2)) / (2 * m))}).toReal := by
  have herr : Real.sqrt (Real.log (1 / (1/2)) / (2 * m)) < 1/2 := by
    apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1/2)).mpr
    rw [hn, show (1:ℝ)/(1/2) = 2 by norm_num]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  suffices h : ∀ S : Fin m → X, ¬(∀ h ∈ H, GeneralizationError P (fun _ => 0) h ≤
      EmpiricalMarginLoss (1/2) S (fun _ => 0) h +
      (4 * ((2 : ℕ) : ℝ) / (1/2)) * RademacherComplexity P (Proj1 H) m +
      Real.sqrt (Real.log (1 / (1/2)) / (2 * m))) by
    simp only [h, Set.ofPred_false, measure_empty, ENNReal.toReal_zero]
    norm_num
  intro S hs
  obtain ⟨b,hb⟩ := (finite_range S).bddAbove
  obtain ⟨t,ht⟩ := exists_gt b
  have ht' : ∀ i, S i < t := fun i => (hb (mem_range_self i)).trans_lt ht
  specialize hs (score (threshold t)) ⟨_, threshold_mem t, rfl⟩
  rw [risk, loss _ ht', Nat.cast_ofNat] at hs
  linarith [bound m hm hn]

end Folded.Ex

open Folded Folded.Ex
set_option linter.unusedVariables false in
theorem solution : ¬ (∀
    {X : Type} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (k : ℕ) (hk : 2 ≤ k) (f : X → Fin k) (hf : Measurable f) (H : Set (X × Fin k → ℝ))
    (hHb : ∃ M : ℝ, ∀ h ∈ H, ∀ z : X × Fin k, |h z| ≤ M)
    (hHmeas : ∀ h ∈ H, ∀ y : Fin k, Measurable (fun x => h (x, y)))
    (m : ℕ) (hm : 0 < m)
    (hHsup : Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Proj1 H) S))
    (ρ : ℝ) (hρ : 0 < ρ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) ,
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | ∀ h ∈ H, GeneralizationError D f h ≤
        EmpiricalMarginLoss ρ S f h + (4 * (k : ℝ) / ρ) * RademacherComplexity D (Proj1 H) m +
          Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal) := by
  intro hyp
  have hsup (m : ℕ) : Measurable (fun S : Fin m → X =>
      EmpiricalRademacherComplexity (Proj1 H) S) := by
    rw [proj]
    exact erc_meas e e_inj e_meas m
  have bad (m : ℕ) (hm : 0 < m) (hn : (m : ℝ) = 4096) : False :=
    fails m hm hn (hyp P 2 le_rfl (fun _ => 0) measurable_const H H_bdd H_meas m hm (hsup m)
      (1/2) (by norm_num) (1/2) (by norm_num) (by norm_num))
  exact bad 4096 (by decide) (by norm_num)

