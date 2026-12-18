-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P63.depolarizingApproximateMajorization
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T06:34:40.822713+00:00
-- url     : https://prove2.me/submissions/37d37724-a0bd-4456-b281-c0df48b7dfcf

import Theorems.hex_41.hex_37.Thm_QAlgorithms_Papers_Independent_Information100_P63_logDeterminantOrdering
import Definitions.hex_25.hex_7e.Def_QAlgorithms_Papers_Independent_Information100_P63
noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder

open Filter MeasureTheory

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P63

attribute [local instance] Classical.propDecidable Classical.decEq



open Real Finset
namespace DefectKernel

-- Errors contributed by a finite collection of dyadic bins.
noncomputable def loss (N : ℕ) (L : ℝ) :=
  ∑ j ∈ range N, min 1 (L/2^(j+1))

lemma step (N : ℕ) (L : ℝ) : loss (N+1) L = min 1 (L/2) + loss N (L/2) := by
  unfold loss
  rw [sum_range_succ',add_comm]
  simp only [zero_add,pow_one]
  congr 1
  apply sum_congr rfl
  intro i _
  congr 1
  ring

lemma geom (N : ℕ) (L : ℝ) (h : 0 ≤ L) : loss N L ≤ L := by
  induction N generalizing L with
  | zero => simpa [loss] using h
  | succ n ih =>
    rw [step]
    linarith [min_le_right (1:ℝ) (L/2), ih (L/2) (by positivity)]

lemma tail (N : ℕ) (L : ℝ) (h : 1 ≤ L) : loss N L ≤ 1 + (3/2)*log L := by
  have h2 : (2:ℝ)/3 ≤ log 2 := by
    have a : exp 1 < (2.72:ℝ) := by linarith [Real.exp_one_lt_d9]
    have b : exp 1 ^ 2 < (2:ℝ)^3 := by nlinarith [exp_pos 1]
    rw [← exp_nat_mul, ← exp_log (by norm_num : (0:ℝ)<2), ← exp_nat_mul, exp_lt_exp] at b
    norm_num at b
    linarith
  induction N generalizing L with
  | zero => simp only [loss,range_zero,sum_empty]; linarith [log_nonneg h]
  | succ n ih =>
    by_cases hl : L ≤ 2
    · have a := strictConcaveOn_log_Ioi.concaveOn.2 (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
        (show (2:ℝ) ∈ Set.Ioi 0 by norm_num) (sub_nonneg.mpr hl) (sub_nonneg.mpr h)
        (by ring)
      simp only [smul_eq_mul, log_one, mul_zero,zero_add] at a
      rw [show (2-L)*1+(L-1)*2 = L by ring] at a
      nlinarith [geom (n+1) L (by linarith)]
    · rw [step]
      have b := ih (L/2) (by linarith)
      rw [log_div (by linarith) (by norm_num)] at b
      linarith [min_le_left (1:ℝ) (L/2)]

lemma headBound {q L : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hL : 1 ≤ L)
    (he : L = 1 - log q) :
    (2*q/L)*log (1 + L/(2*q)) ≤ q*(2+log L/2) := by
  have hpos : 0 < L := by linarith
  have a : log (q + L/2) ≤ L/2 := by
    linarith [log_le_sub_one_of_pos (show 0 < q + L/2 by positivity)]
  have b := log_le_sub_one_of_pos (show 0 < 4/L by positivity)
  rw [log_div (by norm_num) hpos.ne'] at b
  have b' := (le_div_iff₀ hpos).mp (show log 4 - log L + 1 ≤ 4/L by linarith)
  have c : 1 ≤ log 4 := by
    rw [le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hlog : log (1 + L/(2*q)) ≤ L*(1+log L/4) := by
    rw [show 1 + L/(2*q) = (q+L/2)/q by field_simp,
        log_div (by positivity) hq.ne']
    nlinarith
  refine (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2*q/L)).trans_eq ?_
  field_simp
  ring
end DefectKernel
open Finset Real
namespace Spectral
open DefectKernel
set_option maxHeartbeats 1000000
def f (t u : ℝ) := t * log (1+u/t)

lemma basic {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) : 0 ≤ f t u ∧ f t u ≤ u := by
  have h : 0 ≤ u/t := by positivity
  refine ⟨mul_nonneg ht.le (log_nonneg (by linarith)),?_⟩
  rw [f,mul_comm,← le_div_iff₀ ht]
  linarith [log_le_sub_one_of_pos (show 0 < 1+u/t by positivity)]

lemma second {u : ℝ} (hu : 0 ≤ u) : u - u^2/2 ≤ log (1+u) := by
  let g := fun x : ℝ => log (1+x) - x + x^2/2
  have inc : MonotoneOn g (Set.Ici 0) := by
    have dg (x : ℝ) (hx : 0 ≤ x) : HasDerivAt g (1/(1+x) - 1 + 2*x/2) x := by
      have a := hasDerivAt_id' x
      simpa [g] using! ((((a.const_add 1).log (by linarith)).sub a).add ((a.pow 2).div_const 2))
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x hx =>
      (dg x hx).continuousAt.continuousWithinAt) (fun x hx =>
      (dg x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have h : 0 ≤ x := interior_subset hx
    rw [(dg x h).deriv]
    field_simp
    nlinarith [sq_nonneg x]
  have h := inc (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr hu) hu
  simp [g] at h
  linarith

variable {I : Type} [Fintype I] {y : I → ℝ} {q : ℝ}
def Bins (y : I → ℝ) (q : ℝ) := ∀ s : Finset I,
    (∀ i ∈ s, ∀ j ∈ s, y i < 2*y j) → ∑ i ∈ s, y i ≤ q

lemma count (bins : Bins y q) (hq : 0 ≤ q) (N : ℕ) (s : Finset I) (hs : s.card ≤ N)
    (r : ℝ) (hr : 0 < r) (hy : ∀ i ∈ s, r ≤ y i) :
    (s.card:ℝ)*r ≤ 2*q := by
  induction N generalizing s r with
  | zero => simp [show s = ∅ from card_eq_zero.mp (by omega),hq]
  | succ n ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h,hq]
    obtain ⟨a,ha,hm⟩ := s.exists_min_image y h
    have hp := hr.trans_le (hy a ha)
    let P := fun i => y i < 2*y a
    let A := s.filter P
    let B := s.filter fun i => ¬ P i
    have hA : (A.card:ℝ)*r ≤ q := by
      calc
        _ = ∑ _i ∈ A, r := by simp
        _ ≤ ∑ i ∈ A, y i := sum_le_sum fun i hi => hy i (mem_filter.mp hi).1
        _ ≤ _ := bins A fun i hi j hj =>
          lt_of_lt_of_le (show y i < 2*y a from (mem_filter.mp hi).2)
            (by linarith [hm j (mem_filter.mp hj).1])
    have hc : A.card + B.card = s.card := card_filter_add_card_filter_not P
    have hca : 0 < A.card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,show y a < 2*y a by linarith⟩⟩
    have hB := ih B (by omega) (2*r) (by positivity) (fun i hi => by
      have hi' : ¬ y i < 2*y a := (mem_filter.mp hi).2
      linarith [hy a ha])
    rw [← hc,Nat.cast_add,add_mul]
    linarith

lemma dyadic (bins : Bins y q) (hq : 0 ≤ q) (hy : ∀ i, 0 ≤ y i) {t : ℝ} (ht : 0 < t)
    (N : ℕ) (s : Finset I) (hs : s.card ≤ N) (L : ℝ) (hL : 0 < L)
    (h : ∀ i ∈ s, y i ≤ L*t) :
    ∑ i ∈ s, (y i - f t (y i)) ≤ q * loss N L := by
  have pos (m : ℕ) (x : ℝ) (hx : 0 < x) : 0 ≤ q * loss m x := by
    unfold loss; exact mul_nonneg hq (sum_nonneg fun _ _ => by positivity)
  induction N generalizing s L with
  | zero => simp [show s = ∅ from card_eq_zero.mp (by omega),loss]
  | succ n ih =>
    rcases s.eq_empty_or_nonempty with he|he
    · rw [he,sum_empty]; exact pos _ _ hL
    obtain ⟨a,ha,hm⟩ := s.exists_max_image y he
    rcases (hy a).eq_or_lt with hz|hz
    · apply le_trans _ (pos _ _ hL)
      exact sum_nonpos fun i hi => by linarith [hm i hi,(basic (hy i) ht).1]
    let P := fun i => y a / 2 < y i
    let A := s.filter P
    let B := s.filter fun i => ¬ P i
    have hc : A.card + B.card = s.card := card_filter_add_card_filter_not P
    have hca : 0 < A.card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,show y a/2 < y a by linarith⟩⟩
    have hB := ih B (by omega) (L/2) (by positivity) (fun i hi => by
      have hi' : ¬ y a/2 < y i := (mem_filter.mp hi).2
      linarith [h a ha])
    have mass := bins A (fun i hi j hj => by
      have hj' : y a / 2 < y j := (mem_filter.mp hj).2
      linarith [hm i (mem_filter.mp hi).1])
    have hA : ∑ i ∈ A, (y i - f t (y i)) ≤ q * min 1 (L/2) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right mass (by positivity : 0 ≤ min 1 (L/2)))
      rw [sum_mul]
      refine sum_le_sum fun i hi => ?_
      have u := hy i
      rw [mul_min_of_nonneg _ _ u,mul_one]
      refine le_min (by linarith [(basic u ht).1]) ?_
      have hsec := second (div_nonneg u ht.le)
      have hh : y i / t ≤ L := (div_le_iff₀ ht).mpr (h i (mem_filter.mp hi).1)
      have w : y i/t - log (1+y i/t) ≤ (y i/t)*(L/2) := by
        nlinarith [div_nonneg u ht.le]
      have w' := mul_le_mul_of_nonneg_left w ht.le
      rw [mul_sub,← mul_assoc,mul_div_cancel₀ _ ht.ne'] at w'
      unfold f
      linarith
    rw [← sum_filter_add_sum_filter_not s P,step,mul_add]
    exact add_le_add hA hB

lemma headSum {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (xs : ∑ i, x i = 1)
    (s : Finset I) {t z : ℝ} (ht : 0 < t) (hz : 0 < z) (hc : s.card*t ≤ z) :
    ∑ i ∈ s, f t (x i) ≤ z * log (1 + 1/z) := by
  let A := log (1 + 1/z) - 1/(z+1)
  have ha : 0 ≤ A := by
    have a := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1 + 1/z by positivity))
    rw [log_inv,show (1+1/z)⁻¹ = 1-1/(z+1) by field_simp; ring] at a
    unfold A
    linarith
  have point (i : I) : f t (x i) ≤ t*A + z/(z+1)*x i := by
    have u := hx i
    have a := log_le_sub_one_of_pos (show 0 < (1+x i/t)/(1+1/z) by positivity)
    rw [log_div (by positivity) (by positivity)] at a
    calc
      _ ≤ t * (log (1+1/z) + ((1+x i/t)/(1+1/z)-1)) :=
        mul_le_mul_of_nonneg_left (by linarith) ht.le
      _ = _ := by unfold A; field_simp; ring
  have hsum : ∑ i ∈ s, x i ≤ 1 := (sum_le_univ_sum_of_nonneg hx).trans_eq xs
  apply (sum_le_sum (s := s) (fun i _ => point i)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_assoc,← mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_right hc ha)
    (mul_le_mul_of_nonneg_left hsum (show 0 ≤ z/(z+1) by positivity))).trans_eq
  unfold A
  ring

lemma gap {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (xs : ∑ i, x i = 1)
    (hy : ∀ i, 0 ≤ y i) (ys : ∑ i, y i = 1)
    (hq : 0 < q) (hu : q ≤ 1) (bins : Bins y q)
    (ho : ∀ t, 0 < t → ∑ i, f t (y i) ≤ ∑ i, f t (x i))
    (s : Finset I) (sep : ∀ i ∈ s, ∀ j ∈ sᶜ, y j ≤ y i) :
    ∑ i ∈ s, x i - ∑ i ∈ s, y i ≤ q * (3 + 2 * log (log (exp 1/q))) := by
  let L := log (exp 1/q)
  have el : L = 1 - log q := by unfold L; rw [log_div (exp_pos _).ne' hq.ne',log_exp]
  have hl : 1 ≤ L := by linarith [log_nonpos hq.le hu]
  have lp : 0 < L := by linarith
  have ln := log_nonneg hl
  change _ ≤ q * (3+2*log L)
  have triv : 0 ≤ q * (3+2*log L) := by positivity
  have sx := (sum_add_sum_compl s x).trans xs
  have sy := (sum_add_sum_compl s y).trans ys
  by_cases h : ∃ j ∈ sᶜ, 0 < y j
  · obtain ⟨a,ha,hm⟩ := sᶜ.exists_max_image y (by obtain ⟨j,hj,_⟩ := h; exact ⟨j,hj⟩)
    have hr : 0 < y a := by obtain ⟨j,hj,hp⟩ := h; exact hp.trans_le (hm j hj)
    let t := y a/L
    have ht : 0 < t := div_pos hr lp
    have cnt := Spectral.count bins hq.le _ s le_rfl _ hr (fun i hi => sep i hi a ha)
    have h1 := headSum hx xs s ht (show 0 < 2*q/L by positivity)
      (by unfold t; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right cnt lp.le)
    rw [show 1/(2*q/L) = L/(2*q) by field_simp] at h1
    have hh := h1.trans (headBound hq hu hl el)
    have h2 := dyadic bins hq.le hy ht _ sᶜ le_rfl L lp
      (fun i hi => by unfold t; rw [mul_div_cancel₀ _ lp.ne']; exact hm i hi)
    have ht' := h2.trans (mul_le_mul_of_nonneg_left (tail _ L hl) hq.le)
    rw [sum_sub_distrib] at ht'
    have fx := sum_add_sum_compl s (fun i => f t (x i))
    have fy := sum_add_sum_compl s (fun i => f t (y i))
    have tx : ∑ i ∈ sᶜ, f t (x i) ≤ ∑ i ∈ sᶜ, x i := sum_le_sum fun i _ => (basic (hx i) ht).2
    have ty : 0 ≤ ∑ i ∈ s, f t (y i) := sum_nonneg fun i _ => (basic (hy i) ht).1
    linarith only [ho t ht,sx,sy,fx,fy,tx,ty,ht',hh]
  · push Not at h
    have h1 : ∑ i ∈ sᶜ, y i ≤ 0 := sum_nonpos h
    have h2 : 0 ≤ ∑ i ∈ sᶜ, x i := sum_nonneg fun i _ => hx i
    linarith
open Matrix
variable [DecidableEq I] {X : Mat I}

lemma sorted (hX : IsDensityMatrix X) : Antitone (eigen X) := by
  have he : eigen X = hX.1.isHermitian.eigenvalues₀ := by
    funext j; simp [eigen,ascEigenvalues,hX.1.isHermitian]
  rw [he]
  exact hX.1.isHermitian.eigenvalues₀_antitone

lemma eqeig (hX : IsDensityMatrix X) (i : I) :
    eigen X ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I)) :
      Fin (Fintype.card I) ≃ I).symm i) = hX.1.isHermitian.eigenvalues i := by
  simp [eigen,ascEigenvalues,hX.1.isHermitian,Matrix.IsHermitian.eigenvalues]

lemma state (hX : IsDensityMatrix X) : (∀ i, 0 ≤ eigen X i) ∧ ∑ i, eigen X i = 1 := by
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I)) :
      Fin (Fintype.card I) ≃ I).symm
  constructor
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [show eigen X (e i) = _ from eqeig hX i]
    exact hX.1.eigenvalues_nonneg _
  · rw [← e.sum_comp (eigen X)]
    have h := hX.2
    rw [hX.1.isHermitian.trace_eq_sum_eigenvalues] at h
    simp_rw [show ∀ i, eigen X (e i) = _ from eqeig hX]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    exact h

lemma ld (hX : IsDensityMatrix X) {t : ℝ} (ht : 0 < t) :
    ∑ i, f t (eigen X i) = t * (logDet t X - Fintype.card I * log t) := by
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I)) :
      Fin (Fintype.card I) ≃ I).symm
  have de : det ((t:ℂ) • (1 : Mat I) + X) = ((∏ i, (t + eigen X i) : ℝ) : ℂ) := by
    have h := Matrix.eval_charpoly X (-(t:ℂ))
    rw [hX.1.isHermitian.charpoly_eq, Polynomial.eval_prod,
      show Matrix.scalar I (-(t:ℂ)) - X = -((t:ℂ) • (1 : Mat I) + X) by
        ext i j; simp [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply]; split <;> ring,
      det_neg] at h
    rw [← e.prod_comp (fun i => t + eigen X i),Complex.ofReal_prod]
    apply mul_left_cancel₀ (show (-1:ℂ)^Fintype.card I ≠ 0 by positivity)
    rw [← h]
    conv_rhs => lhs; rw [← card_univ,← prod_const]
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [show eigen X (e i) = _ from eqeig hX i]
    simp
    ring
  have pos (i) := add_pos_of_pos_of_nonneg ht ((state hX).1 i)
  rw [logDet,de,Complex.ofReal_re,log_prod (fun i _ => (pos i).ne')]
  simp only [f,← mul_sum]
  congr 1
  rw [← show ∑ _i : Fin (Fintype.card I), log t = Fintype.card I * log t by simp,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← log_div (pos i).ne' ht.ne',add_div,div_self ht.ne']

lemma spectralBins (hX : IsDensityMatrix X) :
    Bins (eigen X) (concentration X) ∧ 0 < concentration X ∧ concentration X ≤ 1 := by
  obtain ⟨hx,hs⟩ := state hX
  have up (a : ℝ) : intervalMass X a ≤ 1 := by
    rw [← hs]
    exact sum_le_sum fun i _ => by split <;> simp [hx i]
  have bd : BddAbove (Set.range (intervalMass X)) := ⟨1,by rintro _ ⟨a,rfl⟩; exact up a⟩
  have low (a : ℝ) : intervalMass X a ≤ concentration X := le_csSup bd (Set.mem_range_self a)
  have hq : 0 ≤ concentration X := by
    apply le_trans _ (low 0)
    apply sum_nonneg
    intro i _
    split <;> simp [hx i]
  have b : Bins (eigen X) (concentration X) := by
    intro s h
    rcases s.eq_empty_or_nonempty with he|he
    · simpa [he] using hq
    obtain ⟨j,hj,hm⟩ := s.exists_min_image (eigen X) he
    have hp : 0 < eigen X j := by linarith [h j hj j hj]
    let a := -logTwo (eigen X j) - 1
    apply le_trans _ (low a)
    unfold intervalMass
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hx i)
    intro i hi
    have hi' := hp.trans_le (hm i hi)
    have d : 0 < log 2 := log_pos (by norm_num)
    have u := log_lt_log hi' (h i hi j hj)
    rw [log_mul (by norm_num) hp.ne'] at u
    have w := log_le_log hp (hm i hi)
    apply mem_filter.mpr
    refine ⟨mem_univ _,hi',?_,?_⟩
    · unfold a logTwo
      have e := (div_lt_div_of_pos_right u d)
      rw [add_div,div_self d.ne'] at e
      linarith
    · unfold a logTwo
      linarith [div_le_div_of_nonneg_right w d.le]
  refine ⟨b,?_,csSup_le (Set.range_nonempty _) (by rintro _ ⟨a,rfl⟩; exact up a)⟩
  obtain ⟨i,hi⟩ : ∃ i, 0 < eigen X i := by
    by_contra! hn
    linarith [show ∑ i, eigen X i ≤ 0 from sum_nonpos fun i _ => hn i]
  have hh := b {i} (by simp; linarith)
  simpa using hi.trans_le (by simpa using hh : eigen X i ≤ concentration X)
end Spectral
open Spectral


theorem prefixBound {I : Type} [Fintype I] [DecidableEq I] (X Y : Mat I)
    (hX : IsDensityMatrix X) (hY : IsDensityMatrix Y)
    (horder : ∀ t : ℝ, 0 < t → logDet t Y ≤ logDet t X) :
    defect X Y ≤ concentration Y *
      (3 + 2 * Real.log (Real.log (Real.exp 1 / concentration Y))) := by
  obtain ⟨hx,xs⟩ := state hX
  obtain ⟨hy,ys⟩ := state hY
  obtain ⟨bins,hq,hu⟩ := spectralBins hY
  have ho (t : ℝ) (ht : 0 < t) :
      ∑ i, f t (eigen Y i) ≤ ∑ i, f t (eigen X i) := by
    rw [ld hX ht,ld hY ht]
    exact mul_le_mul_of_nonneg_left (by linarith [horder t ht]) ht.le
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k,rfl⟩
  dsimp only [lorenz]
  rw [← sum_filter,← sum_filter]
  apply gap hx xs hy ys hq hu bins ho
  intro i hi j hj
  apply sorted hY
  simp only [mem_compl,mem_filter,mem_univ,true_and,not_lt] at hi hj
  exact Fin.le_def.mpr (hi.le.trans hj)

open Finset Real
namespace ProductScore
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
def weight (p : I → ℝ) (w : Fin n → I) := ∏ i, p (w i)
def total (v : I → ℝ) (w : Fin n → I) := ∑ i, v (w i)
def score (p : I → ℝ) (a b i : I) : ℝ :=
  (if i = a then (p a)⁻¹ else 0) - (if i = b then (p b)⁻¹ else 0)

variable {p : I → ℝ} {a b : I}

lemma mass (hp : ∑ i, p i = 1) (n : ℕ) : ∑ w : Fin n → I, weight p w = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : Fin n) i => p i)]
  simp [hp]

lemma identity (ha : 0 < p a) (hb : 0 < p b) (v : I → ℝ) (f : ℝ → ℝ) (n : ℕ) :
    ∑ w : Fin (n+1) → I, weight p w * total (score p a b) w * f (total v w) =
      ((n:ℝ)+1) * ∑ u : Fin n → I, weight p u *
        (f (v a + total v u) - f (v b + total v u)) := by
  let T (i : Fin (n+1)) (w : Fin (n+1) → I) :=
    weight p w * score p a b (w i) * f (total v w)
  have inv (i : Fin (n+1)) : ∑ w, T i w = ∑ w, T 0 w := by
    let e := Equiv.swap (0 : Fin (n+1)) i
    let E : (Fin (n+1) → I) ≃ (Fin (n+1) → I) := Equiv.arrowCongr e (Equiv.refl I)
    rw [← E.sum_comp (T 0)]
    refine sum_congr rfl fun w _ => ?_
    have ew : E w = fun j => w (e.symm j) := rfl
    have hw : weight p (E w) = weight p w := by
      rw [ew]; exact e.symm.prod_comp (fun j => p (w j))
    have hv : total v (E w) = total v w := by
      rw [ew]; exact e.symm.sum_comp (fun j => v (w j))
    unfold T
    rw [hw,hv,ew]
    simp [e]
  have first : ∑ w, T 0 w = ∑ u : Fin n → I, weight p u *
        (f (v a + total v u) - f (v b + total v u)) := by
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => I)).sum_comp (T 0), Fintype.sum_prod_type,sum_comm]
    refine sum_congr rfl fun u _ => ?_
    change ∑ i, T 0 (Fin.cons (α := fun _ => I) i u) = _
    simp only [T,weight,total,Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
      score,mul_sub,sub_mul,mul_ite,ite_mul,mul_zero,zero_mul,sum_sub_distrib,
      sum_ite_eq',mem_univ,if_true]
    field_simp
  rw [← first]
  simp only [total,mul_sum,sum_mul]
  rw [sum_comm]
  change ∑ i, ∑ w, T i w = _
  simp_rw [inv]
  simp [mul_sum]

lemma variance (ha : 0 < p a) (hb : 0 < p b) (hab : a ≠ b) (hp : ∑ i, p i = 1) (n : ℕ) :
    ∑ w : Fin (n+1) → I, weight p w * (total (score p a b) w)^2 =
      ((n:ℝ)+1) * ((p a)⁻¹ + (p b)⁻¹) := by
  have e := identity ha hb (score p a b) id n
  simp only [id_eq, add_sub_add_right_eq_sub,← sum_mul,mass hp,one_mul] at e
  simp only [sq,← mul_assoc]
  rw [e]
  simp [score, hab,Ne.symm hab]

def prob (p v : I → ℝ) (n : ℕ) (l r : ℝ) :=
  ∑ w : Fin n → I, weight p w * if l < total v w ∧ total v w ≤ r then (1 : ℝ) else 0

lemma short (ha : 0 < p a) (hb : 0 < p b) (hp : ∑ i, p i = 1)
    (hn : ∀ i, 0 ≤ p i) (v : I → ℝ) (h : v a < v b) (n : ℕ) (l : ℝ) :
    prob p v n l (l + (v b - v a)) ≤
      ((p a)⁻¹ + (p b)⁻¹ + 1) / (2 * √((n:ℝ)+1)) := by
  let f := fun x : ℝ => if x ≤ l + v b then (1:ℝ) else 0
  have step (x : ℝ) : f (v a+x) - f (v b+x) =
      if l < x ∧ x ≤ l + (v b-v a) then (1:ℝ) else 0 := by
    unfold f
    split_ifs <;> grind
  have e := identity ha hb v f n
  simp_rw [step] at e
  let s := √((n:ℝ)+1)
  have sp : 0 < s := by unfold s; positivity
  have ss : s^2 = (n:ℝ)+1 := sq_sqrt (by positivity)
  have hab : a ≠ b := fun g => h.ne (congrArg v g)
  have W := variance ha hb hab hp n
  have point (w : Fin (n+1) → I) :
      2*s * (weight p w * total (score p a b) w * f (total v w)) ≤
        weight p w * (total (score p a b) w)^2 + weight p w * s^2 := by
    have hw : 0 ≤ weight p w := prod_nonneg fun i _ => hn _
    unfold f
    split
    · nlinarith only [mul_nonneg hw (sq_nonneg (total (score p a b) w - s))]
    · simp only [mul_zero]; positivity
  have u := sum_le_sum (s := univ) (fun w _ => point w)
  rw [← mul_sum,e,sum_add_distrib,W,← sum_mul,mass hp,ss] at u
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity)
  change ((n:ℝ)+1) * (prob p v n l (l + (v b-v a)) * (2*s)) ≤ _
  unfold prob
  linarith only [u]

lemma unitInterval (ha : 0 < p a) (hb : 0 < p b) (hp : ∑ i, p i = 1)
    (hn : ∀ i, 0 ≤ p i) (v : I → ℝ) (h : v a < v b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n l, prob p v n l (l+1) ≤ C / √((n:ℝ)+1) := by
  let d := v b - v a
  have hd : 0 < d := sub_pos.mpr h
  obtain ⟨m,hm⟩ := exists_nat_gt (1/d)
  have hh := (div_lt_iff₀ hd).mp hm
  let c := ((p a)⁻¹ + (p b)⁻¹ + 1)/2
  refine ⟨max 1 (m*c),le_max_left _ _,?_⟩
  intro n l
  have many (k : ℕ) : prob p v n l (l+k*d) ≤ k * (c/√((n:ℝ)+1)) := by
    induction k with
    | zero =>
      simp [prob,show ∀ x : ℝ, ¬(l < x ∧ x ≤ l) from fun x e => (not_lt_of_ge e.2) e.1]
    | succ k ih =>
      push_cast
      rw [add_mul,one_mul,add_mul,one_mul,← add_assoc]
      have sh : prob p v n (l+k*d) (l+k*d+d) ≤ c/√((n:ℝ)+1) := by
        unfold c
        refine (short ha hb hp hn v h n (l+k*d)).trans_eq ?_
        field_simp
      refine le_trans ?_ (add_le_add ih sh)
      unfold prob
      rw [← sum_add_distrib]
      refine sum_le_sum fun w _ => ?_
      have hw : 0 ≤ weight p w := prod_nonneg fun i _ => hn _
      split_ifs <;> grind
  refine le_trans ?_ ((many m).trans ?_)
  · unfold prob
    refine sum_le_sum fun w _ => ?_
    have hw : 0 ≤ weight p w := prod_nonneg fun i _ => hn _
    split_ifs <;> grind
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
end ProductScore

open Matrix Real Finset ProductScore
namespace Copies
set_option maxHeartbeats 1200000
variable {I : Type} [Fintype I] [DecidableEq I] {Y : Mat I}

lemma tensorMul (n : ℕ) (A B : Mat I) :
    tensorPower n (A * B) = tensorPower n A * tensorPower n B := by
  ext i j
  simp only [tensorPower, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun l k => A (i l) k * B k (j l))]
  simp [prod_mul_distrib]

lemma tensorDiag (n : ℕ) (p : I → ℝ) :
    tensorPower n (diagonal fun i => (p i:ℂ)) =
      diagonal (fun w : Fin n → I => (weight p w:ℂ)) := by
  ext i j
  simp only [tensorPower,diagonal_apply,prod_ite_zero, mem_univ,forall_true_left,
    weight,Complex.ofReal_prod,funext_iff]

lemma tensorOne (n : ℕ) :
    tensorPower n (1 : Mat I) = 1 := by
  ext i j
  simp only [tensorPower,Matrix.one_apply,prod_ite_zero, mem_univ,forall_true_left,prod_const_one,funext_iff]

lemma tensorStar (n : ℕ) (A : Mat I) :
    tensorPower n Aᴴ = (tensorPower n A)ᴴ := by
  ext i j
  simp [tensorPower,conjTranspose_apply]

lemma spectrumSum (h : Y.IsHermitian) (g : ℝ → ℝ) :
    ∑ i, g (eigen Y i) = ∑ i, g (h.eigenvalues i) := by
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I)) :
      Fin (Fintype.card I) ≃ I).symm
  rw [← e.sum_comp (fun i => g (eigen Y i))]
  simp [e,eigen,ascEigenvalues,h,IsHermitian.eigenvalues]

lemma trOne (hY : IsDensityMatrix Y) : ∑ i, hY.1.isHermitian.eigenvalues i = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  have e := hY.2
  rw [hY.1.isHermitian.trace_eq_sum_eigenvalues] at e
  exact e

lemma tensorState (hY : IsDensityMatrix Y) (n : ℕ) :
    IsDensityMatrix (tensorPower n Y) ∧ ∀ g : ℝ → ℝ,
      ∑ i, g (eigen (tensorPower n Y) i) = ∑ w : Fin n → I, g (weight hY.1.isHermitian.eigenvalues w) := by
  let p := hY.1.isHermitian.eigenvalues
  let V : Mat I := hY.1.isHermitian.eigenvectorUnitary
  let U := tensorPower n V
  let D := diagonal (fun w : Fin n → I => (weight p w:ℂ))
  have hv : Vᴴ * V = 1 := hY.1.isHermitian.eigenvectorUnitary.property.1
  have hu : Uᴴ * U = 1 := by unfold U; rw [← tensorStar,← tensorMul,hv,tensorOne]
  have sp : Y = V * diagonal (fun i => (p i:ℂ)) * Vᴴ := by
    have hs := hY.1.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have eq : tensorPower n Y = U * D * Uᴴ := by
    calc
      _ = tensorPower n (V * diagonal (fun i => (p i:ℂ)) * Vᴴ) := congrArg (tensorPower n) sp
      _ = _ := by rw [tensorMul,tensorMul,tensorDiag,tensorStar]
  have hd : D.PosSemidef := PosSemidef.diagonal (fun w => Complex.zero_le_real.mpr
    (prod_nonneg fun i _ => hY.1.eigenvalues_nonneg _))
  have ht : IsDensityMatrix (tensorPower n Y) := by
    rw [eq]
    refine ⟨hd.mul_mul_conjTranspose_same _,?_⟩
    rw [trace_mul_cycle,hu,Matrix.one_mul,show D = _ from rfl]
    unfold D
    rw [trace_diagonal,← Complex.ofReal_sum,mass (trOne hY),Complex.ofReal_one]
  refine ⟨ht,?_⟩
  intro g
  rw [spectrumSum ht.1.isHermitian]
  have hc : (tensorPower n Y).charpoly = D.charpoly := by
    rw [eq,charpoly_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul]
  have hr := ht.1.isHermitian.roots_charpoly_eq_eigenvalues
  rw [hc] at hr
  have hd' : D.charpoly.roots = Multiset.map
      (fun w : Fin n → I => (weight p w:ℂ)) Finset.univ.val := by
    unfold D
    rw [charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have e := congrArg (fun m : Multiset ℂ => (m.map fun c => g c.re).sum) (hr.symm.trans hd')
  simp only [Multiset.map_map,Function.comp_def,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_re] at e
  exact e

lemma mean (hY : IsDensityMatrix Y) :
    vnEntropy Y = ∑ i, hY.1.isHermitian.eigenvalues i * (-logTwo (hY.1.isHermitian.eigenvalues i)) := by
  let V : Mat I := hY.1.isHermitian.eigenvectorUnitary
  have hv : Vᴴ * V = 1 := hY.1.isHermitian.eigenvectorUnitary.property.1
  have hh (g : ℝ → ℝ) : cfc g Y =
      V * diagonal (fun i => (g (hY.1.isHermitian.eigenvalues i):ℂ)) * Vᴴ := by
    rw [hY.1.isHermitian.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl
  rw [vnEntropy,hh,trace_mul_cycle,hv,Matrix.one_mul,trace_diagonal,Complex.re_sum]
  simp only [Complex.ofReal_re,logTwo,Real.logb,mul_neg,sum_neg_distrib]

lemma distinct (hY : IsDensityMatrix Y) (hv : 0 < informationVariance Y) :
    let p := hY.1.isHermitian.eigenvalues
    ∃ a b, 0 < p a ∧ 0 < p b ∧ -logTwo (p a) < -logTwo (p b) := by
  let p := hY.1.isHermitian.eigenvalues
  change ∃ a b, 0 < p a ∧ 0 < p b ∧ -logTwo (p a) < -logTwo (p b)
  by_contra! no
  have e (i) (hi : 0 < p i) : vnEntropy Y = -logTwo (p i) := by
    rw [mean hY]
    calc
      _ = ∑ j, p j * (-logTwo (p i)) := by
        refine sum_congr rfl fun j _ => ?_
        change p j * (-logTwo (p j)) = _
        rcases (show 0 ≤ p j from hY.1.eigenvalues_nonneg j).eq_or_lt with h|h
        · simp [← h]
        · rw [le_antisymm (no i j hi h) (no j i h hi)]
      _ = _ := by rw [← sum_mul,show ∑ j, p j = 1 from trOne hY,one_mul]
  have h := spectrumSum hY.1.isHermitian (fun z => z * (-logTwo z - vnEntropy Y)^2)
  unfold informationVariance at hv
  rw [h] at hv
  apply (not_le.mpr hv)
  refine sum_nonpos fun i _ => ?_
  change p i * (-logTwo (p i) - vnEntropy Y)^2 ≤ 0
  rcases (show 0 ≤ p i from hY.1.eigenvalues_nonneg i).eq_or_lt with h0|h0
  · simp [← h0]
  · simp [e i h0]

lemma intervalBound (hY : IsDensityMatrix Y) (hv : 0 < informationVariance Y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n, concentration (tensorPower n Y) ≤ C / √((n:ℝ)+1) := by
  let p := hY.1.isHermitian.eigenvalues
  let v := fun i => -logTwo (p i)
  obtain ⟨a,b,ha,hb,hab⟩ := distinct hY hv
  have hn : ∀ i, 0 ≤ p i := hY.1.eigenvalues_nonneg
  obtain ⟨C,hC,h⟩ := unitInterval ha hb (trOne hY) hn v hab
  refine ⟨C,hC,?_⟩
  intro n
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨l,rfl⟩
  refine le_trans ?_ (h n l)
  have e := (tensorState hY n).2 (fun z => if 0 < z ∧ l < -logTwo z ∧ -logTwo z ≤ l + 1 then z else 0)
  unfold intervalMass
  rw [e]
  refine sum_le_sum fun w _ => ?_
  have hw : 0 ≤ weight p w := prod_nonneg fun i _ => hn _
  change (if 0 < weight p w ∧ l < -logTwo (weight p w) ∧ -logTwo (weight p w) ≤ l + 1 then weight p w else 0) ≤ weight p w * (if l < total v w ∧ total v w ≤ l+1 then 1 else 0)
  rcases hw.eq_or_lt with hz|hz
  · simp [← hz]
  have hh : -logTwo (weight p w) = total v w := by
    have nz (i : Fin n) (_hi : i ∈ univ) : p (w i) ≠ 0 := by
      intro z
      exact hz.ne' (prod_eq_zero (mem_univ i) z)
    simp [logTwo,weight,log_prod nz,total,v,sum_div]
  rw [hh]
  simp [hz, mul_ite]
end Copies

lemma rateBound {C q : ℝ} {n : ℕ} (hc : 1 ≤ C) (hn : 9 ≤ n)
    (hp : 0 < q) (hu : q ≤ 1) (hb : q ≤ C / √((n:ℝ)+1)) :
    q*(3+2*log (log (exp 1/q))) ≤ defectRate (2*C) n := by
  have hn' : (9:ℝ) ≤ n := by exact_mod_cast hn
  let R := √(n:ℝ)
  have hr : 3 ≤ R := by
    unfold R
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hr' : 0 < R := by linarith
  have rr : R^2 = (n:ℝ) := sq_sqrt (by positivity)
  have ht : 1 ≤ log n := (le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hh : 1 ≤ log R := (le_log_iff_exp_le hr').mpr (by linarith [Real.exp_one_lt_d9])
  have b : q ≤ C/R := hb.trans (div_le_div_of_nonneg_left (by linarith) hr'
    (sqrt_le_sqrt (by linarith)))
  have hl : 0 < log (exp 1/q) := by
    rw [log_div (exp_pos _).ne' hp.ne',log_exp]; linarith [log_nonpos hp.le hu]
  let z := 1/(R*q)
  have hz : 0 < z := by unfold z; positivity
  have hi : log (exp 1/q) ≤ log n * (1+z) := by
    have h := log_le_sub_one_of_pos hz
    have ez : log z = -(log R + log q) := by
      unfold z; rw [one_div,log_inv,log_mul hr'.ne' hp.ne']
    have en : log n = 2 * log R := by rw [← rr,log_pow]; norm_num
    rw [log_div (exp_pos _).ne' hp.ne',log_exp]
    nlinarith
  have c : log (log (exp 1/q)) ≤ log (log n) + z := by
    have u := log_le_log hl hi
    rw [log_mul (by linarith) (by positivity)] at u
    linarith [log_le_sub_one_of_pos (show 0 < 1+z by positivity)]
  have h2 : log (log n) ≤ logTwo (logTwo n) := by
    have l2 : 0 < log 2 := log_pos (by norm_num)
    have l2' : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    unfold logTwo
    rw [le_div_iff₀ l2]
    exact (mul_le_of_le_one_right (log_nonneg ht) l2').trans
      (log_le_log (by linarith) (le_div_iff₀ l2 |>.mpr
        (mul_le_of_le_one_right (by linarith) l2')))
  have qz : q*z = 1/R := by unfold z; field_simp
  change _ ≤ 2*C/R * (logTwo (logTwo n)+6)
  have v := mul_le_mul_of_nonneg_right b (show 0 ≤ 3+2*log (log n) by linarith [log_nonneg ht])
  have u := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C/R by positivity)
  have w : 1/R ≤ C/R := div_le_div_of_nonneg_right hc hr'.le
  have cq := mul_le_mul_of_nonneg_left c hp.le
  rw [mul_div_assoc]
  linarith only [v,u,w,cq,qz,show 0 < 1/R by positivity]

theorem iidReferenceProved (d : ℕ) (hd : 0 < d) (Y : Mat (Fin d)) (hY : IsDensityMatrix Y)
    (hv : 0 < informationVariance Y) :
    ∃ k : ℝ, 0 < k ∧ ∃ n0 : ℕ, 4 ≤ n0 ∧ ∀ n ≥ n0,
      ∀ X : Mat (Fin n → Fin d), IsDensityMatrix X →
      (∀ t : ℝ, 0 < t → logDet t (tensorPower n Y) ≤ logDet t X) →
      defect X (tensorPower n Y) ≤ defectRate k n := by
  obtain ⟨C,hC,h⟩ := Copies.intervalBound hY hv
  refine ⟨2*C,by linarith,9,by decide,?_⟩
  intro n hn X hX horder
  have hs := (Copies.tensorState hY n).1
  obtain ⟨_,hp,hu⟩ := Spectral.spectralBins hs
  exact (prefixBound _ _ hX hs horder).trans (rateBound hC hn hp hu (h n))



open scoped Matrix ComplexConjugate ComplexOrder

open Filter MeasureTheory

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P63



open Matrix
namespace Depol
variable {d n : ℕ} {p : ℝ}
set_option maxHeartbeats 1200000

lemma params (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d) :
    0 < beta d p ∧ 0 ≤ beta d p + (1-p)*d ∧ 0 < alpha d p := by
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd' : (0:ℝ) < d := by linarith
  have h2 : (0:ℝ) < (d:ℝ)^2 - 1 := by nlinarith
  have b := (le_div_iff₀ h2).mp hm
  have hc : 0 ≤ beta d p + (1-p)*d := by
    unfold beta
    field_simp
    nlinarith
  refine ⟨div_pos hp hd',hc,?_⟩
  unfold alpha
  field_simp
  nlinarith [mul_pos hp (show (0:ℝ) < (d:ℝ)-1 by linarith)]

def choi (hd : 0 < d) (p : ℝ) : Mat (Fin d × Fin d) :=
  fun a b => QuditFidelity.depolarizingMap d hd p (single a.1 b.1 1) a.2 b.2

lemma tr (i j : Fin d) : (single i j (1:ℂ)).trace = if i = j then 1 else 0 := by
  simp [trace,single_apply,ite_and,eq_comm]

lemma cp (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d) :
    (choi (by omega : 0 < d) p).PosSemidef := by
  let v : Fin d × Fin d → ℂ := fun a => if a.1 = a.2 then 1 else 0
  let W := vecMulVec v (star v)
  have hw : W.PosSemidef := posSemidef_vecMulVec_self_star v
  have ww : W * W = (d:ℂ) • W := by
    have hv : star v ⬝ᵥ v = (d:ℂ) := by
      simp [dotProduct,Fintype.sum_prod_type,v]
    unfold W
    rw [vecMulVec_mul_vecMulVec,hv]
    ext i j
    simp [mul_left_comm]
  let P := (d:ℂ)⁻¹ • W
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have dn : (d:ℂ) ≠ 0 := by exact_mod_cast dp.ne'
  have pp : P * P = P := by
    unfold P
    rw [smul_mul_assoc,mul_smul_comm,ww,smul_smul,smul_smul,mul_assoc,inv_mul_cancel₀ dn,mul_one]
  have ph : P.PosSemidef := hw.smul (by simpa using Complex.zero_le_real.mpr (inv_nonneg.mpr dp.le) : (0:ℂ) ≤ (d:ℂ)⁻¹)
  have qh : (1-P).PosSemidef := by
    have h := posSemidef_self_mul_conjTranspose (1-P)
    rwa [conjTranspose_sub,conjTranspose_one,ph.isHermitian.eq,sub_mul,one_mul,mul_sub,mul_one,pp,sub_self,sub_zero] at h
  obtain ⟨hb,hc,_⟩ := params hd hp hm
  have ident : choi (by omega : 0 < d) p =
      (beta d p : ℂ) • (1-P) + ((beta d p + (1-p)*d : ℝ):ℂ) • P := by
    have e : choi (by omega : 0 < d) p = (beta d p : ℂ) • (1 : Mat (Fin d × Fin d)) +
        ((1-p:ℝ):ℂ) • W := by
      ext ⟨i,j⟩ ⟨k,l⟩
      simp only [choi,QuditFidelity.depolarizingMap,tr,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_apply,single_apply,W,vecMulVec_apply,Pi.star_apply,v,beta,Prod.mk.injEq]
      split_ifs <;> simp <;> grind
    rw [e,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,smul_sub,add_smul,
      show ((↑(1-p:ℝ):ℂ) * d) • P = ((1-p:ℝ):ℂ) • W by
        unfold P; rw [smul_smul,mul_assoc,mul_inv_cancel₀ dn,mul_one]]
    abel
  rw [ident]
  exact (qh.smul (Complex.zero_le_real.mpr hb.le)).add (ph.smul (Complex.zero_le_real.mpr hc))

abbrev Reg (d n : ℕ) := Fin n → Fin d

lemma outPSD (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d)
    (X : Mat (Reg d n)) (hX : X.PosSemidef) : (depolarizingN d n p X).PosSemidef := by
  have hd' : 0 < d := by omega
  let L := Reg d n × Reg d n
  let J (s : Finset (Fin n)) : Mat L := Matrix.of fun a b => X a.1 b.1 *
    ∏ i ∈ s, choi hd' p (a.1 i,a.2 i) (b.1 i,b.2 i)
  have hj (s : Finset (Fin n)) : (J s).PosSemidef := by
    induction s using Finset.induction_on with
    | empty =>
      have ez : J ∅ = X.submatrix Prod.fst Prod.fst := by ext; simp [J]
      rw [ez]; exact hX.submatrix _
    | @insert i s hi ih =>
      have he : J (insert i s) = J s ⊙ (choi hd' p).submatrix
          (fun a : L => (a.1 i,a.2 i)) (fun a : L => (a.1 i,a.2 i)) := by
        ext a b
        rw [hadamard_apply,submatrix_apply]
        simp only [J,of_apply,Finset.prod_insert hi]
        ring
      rw [he]
      exact ih.hadamard ((cp hd hp hm).submatrix _)
  let B : Matrix L (Reg d n) ℂ := Matrix.of fun a b => if a.2 = b then 1 else 0
  have eq : depolarizingN d n p X = Bᴴ * J Finset.univ * B := by
    ext i j
    simp only [Matrix.mul_apply,conjTranspose_apply]
    simp [depolarizingN,hd',piSuperop,B,J,L,
      Fintype.sum_prod_type,choi]
    exact Finset.sum_comm
  rw [eq]
  exact (hj _).conjTranspose_mul_mul_same B

lemma outTrace (hd : 0 < d) (X : Mat (Reg d n)) (hX : X.trace = 1) :
    (depolarizingN d n p X).trace = 1 := by
  have e (i j : Fin d) : ∑ y, choi hd p (i,y) (j,y) = if i = j then 1 else 0 := by
    change (QuditFidelity.depolarizingMap d hd p (single i j 1)).trace = _
    rw [QuditFidelity.depolarizingMap,trace_add,trace_smul,trace_smul,trace_one,tr,Fintype.card_fin]
    have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    split <;> push_cast <;> simp [smul_eq_mul,hd']
  have g (x y : Reg d n) : ∑ z : Reg d n, ∏ i, choi hd p (x i,z i) (y i,z i) =
      if x = y then 1 else 0 := by
    rw [← Fintype.prod_sum (fun i j => choi hd p (x i,j) (y i,j))]
    simp_rw [e]
    split_ifs with h
    · simp [h]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rw [depolarizingN,dif_pos hd]
  change (∑ z : Reg d n, ∑ x, ∑ y, X x y * ∏ i, choi hd p (x i,z i) (y i,z i)) = 1
  rw [Finset.sum_comm,← hX]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,g]
  simp

def wt (d : ℕ) (p : ℝ) (j : Fin d) := if j.val = 0 then alpha d p else beta d p
def base (d : ℕ) (p : ℝ) : Mat (Fin d) := diagonal fun j => (wt d p j : ℂ)

lemma baseState (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d) :
    IsDensityMatrix (base d p) := by
  obtain ⟨hb,_,ha⟩ := params hd hp hm
  have hd' : 0 < d := by omega
  haveI : NeZero d := ⟨hd'.ne'⟩
  refine ⟨PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr ?_),?_⟩
  · unfold wt; split <;> positivity
  have e (j : Fin d) : wt d p j = beta d p + if j = 0 then 1-p else 0 := by
    by_cases hj : j = 0
    · subst j; simp [wt,alpha,beta]; ring
    · have h : j.val ≠ 0 := fun e => hj (Fin.ext e)
      simp [wt,h,hj]
  have dn : (d:ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  simp [base,trace,e,Finset.sum_add_distrib,beta, apply_ite Complex.ofReal]
  field_simp
  ring

lemma rangeEig (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d) :
    Set.range (eigen (base d p)) = Set.range (wt d p) := by
  have h := (baseState hd hp hm).1.isHermitian
  have he : eigen (base d p) = h.eigenvalues₀ := by
    funext j
    simp [eigen,ascEigenvalues,h]
  rw [he,← show Set.range h.eigenvalues = Set.range h.eigenvalues₀ from
    EquivLike.range_comp _ _ ,← h.spectrum_real_eq_range_eigenvalues]
  ext x
  rw [← spectrum.algebraMap_mem_iff ℂ,base,spectrum_diagonal]
  simp [Set.mem_range]

lemma varPos (hd : 2 ≤ d) (hp : 0 < p) (hm : p ≤ pMax d) (hne : p ≠ 1) :
    0 < informationVariance (base d p) := by
  obtain ⟨hb,_,ha⟩ := params hd hp hm
  have he := rangeEig hd hp hm
  have pos (j) : 0 < eigen (base d p) j := by
    obtain ⟨k,hk⟩ : eigen (base d p) j ∈ Set.range (wt d p) := by rw [← he]; exact Set.mem_range_self j
    rw [← hk,wt]; split <;> positivity
  have ex : ∃ j, -logTwo (eigen (base d p) j) - vnEntropy (base d p) ≠ 0 := by
    by_contra! hc
    have all (i : Fin d) : -logTwo (wt d p i) - vnEntropy (base d p) = 0 := by
      obtain ⟨j,ej⟩ : wt d p i ∈ Set.range (eigen (base d p)) := by rw [he]; exact Set.mem_range_self i
      rw [← ej,hc]
    have a := all ⟨0,by omega⟩
    have b := all ⟨1,by omega⟩
    simp [wt] at a b
    have eq : logTwo (alpha d p) = logTwo (beta d p) := by linarith
    have eq' := Real.log_injOn_pos (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb) ((div_left_inj' (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne').mp eq)
    unfold alpha beta at eq'
    exact hne (by linarith)
  obtain ⟨j,hj⟩ := ex
  exact Finset.sum_pos' (fun i _ => mul_nonneg (pos i).le (sq_nonneg _))
    ⟨j,Finset.mem_univ _,mul_pos (pos j) (sq_pos_of_ne_zero hj)⟩
end Depol


theorem solution (d : ℕ) (hd : 2 ≤ d) (p : ℝ)
    (hp : 0 < p) (hpmax : p ≤ pMax d) (hpone : p ≠ 1) :
    ∃ k : ℝ, 0 < k ∧ ∃ n0 : ℕ, 4 ≤ n0 ∧ ∀ n ≥ n0,
      ∀ X : Mat (Fin n → Fin d), IsDensityMatrix X →
        defect (depolarizingN d n p X) (reference d n p) ≤ defectRate k n := by
  obtain ⟨k,hk,n0,h0,h⟩ := iidReferenceProved d (by omega) (Depol.base d p)
    (Depol.baseState hd hp hpmax) (Depol.varPos hd hp hpmax hpone)
  refine ⟨k,hk,n0,h0,?_⟩
  intro n hn X hX
  exact h n hn _ ⟨Depol.outPSD hd hp hpmax X hX.1, Depol.outTrace (by omega) X hX.2⟩
    (fun t ht => logDeterminantOrdering d n hd (by omega) p t hp hpmax ht X hX)

end
