-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P63.concentrationControlsDefect
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T05:28:22.191887+00:00
-- url     : https://prove2.me/submissions/8b3a1013-c544-4c54-9819-148d87361fba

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


theorem solution (D : ℕ) (hD : 0 < D) (X Y : Mat (Fin D))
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

end
