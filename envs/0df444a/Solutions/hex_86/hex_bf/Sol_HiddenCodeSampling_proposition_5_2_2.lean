-- Prove2me | solution 2 for HiddenCodeSampling.proposition_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Soumik Ghosh
-- created : 2026-12-12T08:02:06.76046+00:00
-- url     : https://prove2.me/submissions/b0344326-271a-44ba-960c-ac7f4625b91a

import Definitions.hex_3b.hex_6c.Def_HiddenCodeSampling_CoherentNoise
import Mathlib
section
-- PhysicalProofs

-- Source module: PeakedCircuits.SmallBall
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! Continuous angle estimates. The comparison value may lie anywhere on the unit circle. -/
namespace PeakedCircuits.SmallBall

open MeasureTheory Set
open scoped BigOperators Real ENNReal
noncomputable section

def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

@[simp] theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

private theorem chord_ordered (x y : ℝ) (hxy : y ≤ x) (h : x-y ≤ Real.pi) :
    |x-y| ≤ (Real.pi / 2) * ‖phase x - phase y‖ := by
  have hi : x - y ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    constructor <;> linarith [Real.pi_pos]
  simpa [phase, Complex.angle_exp_exp, (toIocMod_eq_self Real.two_pi_pos).2 hi] using
    Complex.angle_le_mul_norm_sub (norm_phase x) (norm_phase y)

/-- On an arc of at most a semicircle, chord distance controls parameter distance. -/
theorem chord_bound (x y : ℝ) (h : |x-y| ≤ Real.pi) :
    |x-y| ≤ (Real.pi / 2) * ‖phase x - phase y‖ := by
  rcases le_total y x with ho | ho
  · exact chord_ordered x y ho ((le_abs_self _).trans h)
  · rw [abs_sub_comm, norm_sub_rev]
    exact chord_ordered y x ho (by linarith [(abs_le.mp h).1])

private theorem roots_product (s : Multiset ℂ) (z w : ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (h : ∀ r ∈ s, ρ * ‖w-r‖ ≤ ‖z-r‖) :
    ρ^s.card * ‖(s.map (fun r => w-r)).prod‖ ≤ ‖(s.map (fun r => z-r)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (by simp)
    have hs := ih (fun r hr => h r (by simp [hr]))
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ]
    calc
      _ = (ρ * ‖w-a‖) * (ρ^s.card * ‖(s.map (fun r => w-r)).prod‖) := by ring
      _ ≤ _ := mul_le_mul ha hs (by positivity) (norm_nonneg _)

/-- A small polynomial value forces at least one small root factor. -/
theorem exists_near_root (p : Polynomial ℂ) (D : ℕ) (hd : p.natDegree ≤ D)
    (z w : ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hsmall : ‖p.eval z‖ < ρ^D * ‖p.eval w‖) :
    ∃ r ∈ p.roots, ‖z-r‖ < ρ * ‖w-r‖ := by
  by_contra! hn
  have hN := (p.card_roots').trans hd
  have hprod := roots_product p.roots z w ρ hρ hn
  have hpow := pow_le_pow_of_le_one hρ h1 hN
  simp only [(IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul]
    at hsmall
  have hh := mul_le_mul_of_nonneg_right hpow (norm_nonneg ((p.roots.map (fun r => w-r)).prod))
  have hh' := mul_le_mul_of_nonneg_left (hh.trans hprod) (norm_nonneg p.leadingCoeff)
  linarith only [hsmall, show ρ^D * (‖p.leadingCoeff‖ * ‖(p.roots.map (fun r => w-r)).prod‖) ≤ _
    by simpa [mul_left_comm, mul_assoc] using hh']

/-- Lebesgue mass of the small relative-distance event for one root. -/
theorem root_arc_mass (a b : ℝ) (hl : b-a ≤ Real.pi) (r w : ℂ) (hw : ‖w‖ = 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hhalf : ρ ≤ 1/2) :
    volume {t : ℝ | t ∈ Icc a b ∧ ‖phase t-r‖ < ρ * ‖w-r‖} ≤
      ENNReal.ofReal (4 * Real.pi * ρ) := by
  apply (Real.volume_le_diam _).trans
  apply EMetric.diam_le
  intro x hx y hy
  change x ∈ Icc a b ∧ _ at hx
  change y ∈ Icc a b ∧ _ at hy
  have root_near (t : ℝ) (ht : ‖phase t-r‖ < ρ * ‖w-r‖) : ‖phase t-r‖ ≤ 4*ρ := by
    have htriangle := dist_triangle w (phase t) r
    simp only [dist_eq_norm] at htriangle
    have hwz : ‖w-phase t‖ ≤ 2 := by simpa [hw, one_add_one_eq_two] using norm_sub_le w (phase t)
    have := mul_le_mul_of_nonneg_left (htriangle.trans (add_le_add_left hwz _)) hρ
    nlinarith [mul_nonneg (sub_nonneg.mpr hhalf) (norm_nonneg (phase t-r))]
  have hd := dist_triangle (phase x) r (phase y)
  simp only [dist_eq_norm] at hd
  rw [norm_sub_rev r (phase y)] at hd
  have hxy : |x-y| ≤ Real.pi := abs_le.mpr ⟨by linarith [hx.1.1, hy.1.2],
    by linarith [hx.1.2, hy.1.1]⟩
  rw [edist_dist, Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ _ := chord_bound x y hxy
    _ ≤ (Real.pi/2) * (4*ρ + 4*ρ) := by
      gcongr
      exact hd.trans (add_le_add (root_near x hx.2) (root_near y hy.2))
    _ = _ := by ring

/-- If the degree after clearing the Laurent shift is at most D, the relative
sublevel set at scale ρ^D has Lebesgue mass at most 4πDρ. Repeated roots are allowed. -/
theorem polynomial_arc_small_ball (p : Polynomial ℂ) (D : ℕ) (hd : p.natDegree ≤ D)
    (a b : ℝ) (hl : b-a ≤ Real.pi) (w : ℂ) (hw : ‖w‖ = 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hhalf : ρ ≤ 1/2) :
    volume {t : ℝ | t ∈ Icc a b ∧ ‖p.eval (phase t)‖ < ρ^D * ‖p.eval w‖} ≤
      (D : ℝ≥0∞) * ENNReal.ofReal (4 * Real.pi * ρ) := by
  classical
  let bad := fun r : ℂ => {t : ℝ | t ∈ Icc a b ∧ ‖phase t-r‖ < ρ * ‖w-r‖}
  calc
    _ ≤ volume (⋃ r ∈ p.roots.toFinset, bad r) := by
      apply measure_mono
      rintro t ⟨ht, hs⟩
      obtain ⟨r, hr, h⟩ := exists_near_root p D hd _ _ ρ hρ (by linarith) hs
      exact mem_iUnion₂.mpr ⟨r, by simpa using hr, ht, h⟩
    _ ≤ ∑ r ∈ p.roots.toFinset, volume (bad r) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _r ∈ p.roots.toFinset, ENNReal.ofReal (4 * Real.pi * ρ) :=
      Finset.sum_le_sum (fun r _ => root_arc_mass a b hl r w hw ρ hρ hhalf)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact (p.roots.toFinset_card_le.trans p.card_roots').trans hd

/-- Cover a finite interval by N semicircles. This permits any fixed angle
width, including a full circle or several periods. -/
theorem polynomial_interval_small_ball (p : Polynomial ℂ) (D : ℕ) (hd : p.natDegree ≤ D)
    (a b : ℝ) (N : ℕ) (hl : b-a ≤ (N:ℝ)*Real.pi) (w : ℂ) (hw : ‖w‖ = 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hhalf : ρ ≤ 1/2) :
    volume {t : ℝ | t ∈ Icc a b ∧ ‖p.eval (phase t)‖ < ρ^D * ‖p.eval w‖} ≤
      (N : ℝ≥0∞) * ((D : ℝ≥0∞) * ENNReal.ofReal (4*Real.pi*ρ)) := by
  let E := fun a b : ℝ => {t : ℝ | t ∈ Icc a b ∧ ‖p.eval (phase t)‖ < ρ^D*‖p.eval w‖}
  change volume (E a b) ≤ _
  induction N generalizing a with
  | zero =>
    apply (measure_mono (show E a b ⊆ Icc a b from fun t ht => ht.1)).trans
    simp only [Real.volume_Icc,Nat.cast_zero,zero_mul] at *
    exact le_of_eq (ENNReal.ofReal_eq_zero.mpr hl)
  | succ n ih =>
    have h : b-(a+Real.pi) ≤ (n:ℝ)*Real.pi := by push_cast at hl; linarith
    calc
      _ ≤ volume (E a (a+Real.pi) ∪ E (a+Real.pi) b) := by
        apply measure_mono
        intro t ht
        rcases le_total t (a+Real.pi) with h | h
        · exact Or.inl ⟨⟨ht.1.1,h⟩,ht.2⟩
        · exact Or.inr ⟨⟨h,ht.1.2⟩,ht.2⟩
      _ ≤ _ := measure_union_le _ _
      _ ≤ _ := add_le_add (polynomial_arc_small_ball p D hd _ _ (by linarith) w hw ρ hρ hhalf)
        (ih (a+Real.pi) h)
      _ = _ := by push_cast; rw [add_mul,one_mul,add_comm]


end
end PeakedCircuits.SmallBall
end

-- Source module: PeakedCircuits.SmallBallProduct
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! A small-ball estimate on a box from univariate bounds. Decomposing the old
value into geometric intervals keeps the power of the tolerance independent of dimension. -/
namespace PeakedCircuits.SmallBall

open MeasureTheory Set
open scoped BigOperators ENNReal Real
noncomputable section

private theorem section_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : Set (X × Y)) (hE : MeasurableSet E) (S : Set X) (hS : MeasurableSet S)
    (v : ℝ) (hv : 0 ≤ v) (hout : ∀ x ∉ S, Prod.mk x ⁻¹' E = ∅)
    (hin : ∀ x ∈ S, ν.real (Prod.mk x ⁻¹' E) ≤ v) :
    (μ.prod ν).real E ≤ μ.real S * v := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg measureReal_nonneg hv)).mp
  rw [ofReal_measureReal, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal,
    Measure.prod_apply hE]
  calc
    _ ≤ ∫⁻ x, S.indicator (fun _ => ENNReal.ofReal v) x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        simpa using ENNReal.ofReal_le_ofReal (hin x hx)
      · simp [Set.indicator_of_notMem hx, hout x hx]
    _ = _ := by rw [lintegral_indicator hS, setLIntegral_const, mul_comm]

private theorem band_cover (u : ℕ → ℝ) (j : ℕ) (x : ℝ) :
    x < u j ∨ u 0 ≤ x ∨ ∃ i ∈ Finset.range j, u (i+1) ≤ x ∧ x < u i := by
  induction j with
  | zero => simpa using (lt_or_ge x (u 0))
  | succ j ih =>
    rcases ih with h | h | ⟨i, hi, h⟩
    · by_cases hj : x < u (j+1)
      · exact Or.inl hj
      · exact Or.inr (Or.inr ⟨j, by simp, le_of_not_gt hj, h⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨i, Finset.mem_range_succ_iff.mpr ((Finset.mem_range.mp hi).le), h⟩)

/-- One tensorization step at the thresholds W B^j. Here B is the per-coordinate
decrease in amplitude, d is the per-coordinate decrease in probability, and c>d
is the retained probability exponent. The constants are independent of j. -/
theorem tensor_step {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : X → ℝ) (f : X × Y → ℝ) (hg : Measurable g) (hf : Measurable f)
    (W B d c A C : ℝ) (hB : 0 ≤ B) (hd : 0 ≤ d) (hc : d < c)
    (hA : 1 ≤ A) (hC : 1 ≤ C)
    (hprev : ∀ i : ℕ, μ.real {x | g x < W*B^i} ≤ C*c^i)
    (hslice : ∀ (x : X) (l : ℕ),
       ν.real {y | f (x,y) < B^l*g x} ≤ A*d^l) (j : ℕ) :
    (μ.prod ν).real {xy | f xy < W*B^j} ≤ C * (1+A+A/(c-d)) * c^j := by
  classical
  let u := fun i : ℕ => W*B^i
  let E := {xy : X × Y | f xy < u j}
  have hE : MeasurableSet E := measurableSet_lt hf measurable_const
  let Ev := fun (S : Set X) => E ∩ Prod.fst ⁻¹' S
  have bound (S : Set X) (hS : MeasurableSet S) (z : ℝ) (hz : 0 ≤ z)
      (hz' : ∀ x ∈ S, ν.real {y | f (x,y) < u j} ≤ z) :
      (μ.prod ν).real (Ev S) ≤ μ.real S * z := by
    apply section_bound μ ν _ (hE.inter (measurable_fst hS)) _ hS z hz
    · intro x hx
      ext y
      simp [Ev, hx]
    · intro x hx
      simpa [Ev, E, Set.preimage, hx] using hz' x hx
  let lo := {x | g x < u j}
  let hi := {x | u 0 ≤ g x}
  let band := fun i : ℕ => {x | u (i+1) ≤ g x ∧ g x < u i}
  have hlo : (μ.prod ν).real (Ev lo) ≤ C*c^j :=
    (bound _ (measurableSet_lt hg measurable_const) 1 (by norm_num)
      (fun x _ => (measureReal_mono (subset_univ _) (μ := ν)).trans (by simp))).trans
      (by simpa [lo, u] using hprev j)
  have hhi : (μ.prod ν).real (Ev hi) ≤ A*d^j := by
    have h := bound hi (measurableSet_le measurable_const hg) (A*d^j) (by positivity) (by
      intro x hx
      apply (measureReal_mono (μ := ν) _).trans (hslice x j)
      intro y hy
      change f (x,y) < W*B^j at hy
      change W*B^0 ≤ g x at hx
      simp only [pow_zero,mul_one] at hx
      exact hy.trans_le (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hx (pow_nonneg hB j)))
    have hμ : μ.real hi ≤ 1 := (measureReal_mono (subset_univ hi)).trans (by simp)
    exact h.trans (by simpa using (mul_le_mul_of_nonneg_right hμ (show 0 ≤ A*d^j by positivity)))
  have hb (i : ℕ) (hi' : i ∈ Finset.range j) :
      (μ.prod ν).real (Ev (band i)) ≤ C*c^i*(A*d^(j-1-i)) := by
    have hij := Finset.mem_range.mp hi'
    apply (bound _ ((measurableSet_le measurable_const hg).inter (measurableSet_lt hg measurable_const))
      (A*d^(j-1-i)) (by positivity) _).trans
    · gcongr
      exact (measureReal_mono (fun x (hx : x ∈ band i) => hx.2) (μ := μ)).trans (hprev i)
    · intro x hx
      apply (measureReal_mono (μ := ν) _).trans (hslice x (j-1-i))
      intro y hy
      have he : j-1-i+(i+1) = j := by omega
      have he' : B^(j-1-i)*u (i+1) = u j := by
        dsimp [u]
        rw [mul_left_comm, ← pow_add, he]
      exact (show f (x,y) < u j from hy).trans_le (he' ▸
        mul_le_mul_of_nonneg_left hx.1 (pow_nonneg hB _))
  have hcover : E ⊆ (Ev lo ∪ Ev hi) ∪ ⋃ i ∈ Finset.range j, Ev (band i) := by
    rintro xy h
    rcases band_cover u j (g xy.1) with h' | h' | ⟨i, hi', h'⟩
    · exact Or.inl (Or.inl ⟨h,h'⟩)
    · exact Or.inl (Or.inr ⟨h,h'⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i,hi',h,h'⟩)
  have sum_bound : (∑ i ∈ Finset.range j, c^i*d^(j-1-i)) ≤ c^j/(c-d) := by
    apply (le_div_iff₀ (sub_pos.mpr hc)).mpr
    rw [geom_sum₂_mul]
    linarith [pow_nonneg hd j]
  calc
    _ ≤ _ := measureReal_mono hcover
    _ ≤ (μ.prod ν).real (Ev lo ∪ Ev hi) +
        (μ.prod ν).real (⋃ i ∈ Finset.range j, Ev (band i)) := measureReal_union_le _ _
    _ ≤ ((μ.prod ν).real (Ev lo) + (μ.prod ν).real (Ev hi)) +
       ∑ i ∈ Finset.range j, (μ.prod ν).real (Ev (band i)) :=
      add_le_add (measureReal_union_le _ _) (measureReal_biUnion_finset_le _ _)
    _ ≤ (C*c^j + A*d^j) + ∑ i ∈ Finset.range j, C*c^i*(A*d^(j-1-i)) :=
      add_le_add (add_le_add hlo hhi) (Finset.sum_le_sum hb)
    _ ≤ _ := by
      simp_rw [show ∀ i : ℕ, C*c^i*(A*d^(j-1-i)) = (C*A)*(c^i*d^(j-1-i)) by intro i; ring,
        ← Finset.mul_sum]
      have hpow := pow_le_pow_left₀ hd hc.le j
      have ha : A*d^j ≤ C*A*c^j := by
        calc
          _ ≤ A*c^j := by gcongr
          _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hC) (mul_nonneg (by linarith : 0 ≤ A)
                        (pow_nonneg (hd.trans hc.le) j))]
      have hsum := mul_le_mul_of_nonneg_left sum_bound (show 0 ≤ C*A by positivity)
      calc
        _ ≤ C*c^j + C*A*c^j + C*A*(c^j/(c-d)) := by linarith
        _ = _ := by ring

end
end PeakedCircuits.SmallBall
end

-- Source module: PeakedCircuits.SmallBallAngles
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace PeakedCircuits.SmallBall

open MeasureTheory Set
open scoped Real ENNReal BigOperators
noncomputable section

/-- A bounded-degree variable, its uniform sampling interval, and its fixed
comparison point. Different variables can have different intervals. -/
structure Arc (I : Type) (D : ℕ) where
  left : ℝ
  right : ℝ
  positive : left < right
  cells : ℕ := 1
  short : right-left ≤ (cells:ℝ)*Real.pi
  powers : I → ℕ
  degree : ∀ i, powers i ≤ D
  witness : ℂ
  unit : ‖witness‖ = 1

namespace Arc
variable {I : Type} {D : ℕ} (s : Arc I D)

def law : Measure ℝ := ProbabilityTheory.cond volume (Icc s.left s.right)

instance : IsProbabilityMeasure s.law :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr s.positive)).ne')
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

def factor : ℝ := 1 + (4*Real.pi*D*s.cells)/(s.right-s.left)

theorem factor_ge_one : 1 ≤ s.factor := by
  unfold factor
  exact le_add_of_nonneg_right (div_nonneg (by positivity) (sub_nonneg.mpr s.positive.le))

theorem relative_tail (p : Polynomial ℂ) (hp : p.natDegree ≤ D) (j : ℕ) :
    s.law.real {t | ‖p.eval (phase t)‖ < ((1/2 : ℝ)^D)^j * ‖p.eval s.witness‖} ≤
      s.factor * (1/2 : ℝ)^j := by
  cases j with
  | zero =>
    simp only [pow_zero, one_mul, mul_one]
    exact ((measureReal_mono (subset_univ _) (μ := s.law)).trans (by simp)).trans s.factor_ge_one
  | succ j =>
    let ρ : ℝ := (1/2)^(j+1)
    have hr : 0 ≤ ρ := by dsimp [ρ]; positivity
    have hh : ρ ≤ 1/2 := by
      simpa only [pow_one] using
        (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) (Nat.le_add_left 1 j))
    have h := polynomial_interval_small_ball p D hp _ _ s.cells s.short s.witness s.unit ρ hr hh
    have he : ((1/2 : ℝ)^D)^(j+1) = ρ^D := by
      dsimp [ρ]; rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [he, measureReal_def, law, ProbabilityTheory.cond_apply measurableSet_Icc, Real.volume_Icc,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_nonneg.mpr s.positive.le)]
    have h' := ENNReal.toReal_mono (by finiteness) h
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity :
      0 ≤ 4 * Real.pi * ρ)] at h'
    change (s.right-s.left)⁻¹ * _ ≤ s.factor*ρ
    calc
      _ ≤ (s.right-s.left)⁻¹ * ((s.cells:ℝ)*((D : ℝ) * (4*Real.pi*ρ))) :=
        mul_le_mul_of_nonneg_left h' (inv_nonneg.mpr (sub_nonneg.mpr s.positive.le))
      _ ≤ _ := by unfold factor; rw [div_eq_mul_inv]; nlinarith only [hr]

end Arc

variable {I : Type} [Fintype I] {D : ℕ}

def Coordinates : List (Arc I D) → Type
  | [] => Unit
  | _ :: tail => Coordinates tail × ℝ

instance coordSpace (s : List (Arc I D)) : MeasurableSpace (Coordinates s) := match s with
  | [] => inferInstanceAs (MeasurableSpace Unit)
  | _ :: t => @MeasurableSpace.prod _ _ (coordSpace t) inferInstance

def boxLaw : (s : List (Arc I D)) → Measure (Coordinates s)
  | [] => Measure.dirac ()
  | h :: t => (boxLaw t).prod h.law

instance boxProbability (s : List (Arc I D)) : IsProbabilityMeasure (boxLaw s) := by
  induction s with
  | nil => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  | cons h t ih => exact @Measure.prod.instIsProbabilityMeasure _ _ _ _ (boxLaw t) h.law ih inferInstance

def monomial : (s : List (Arc I D)) → Coordinates s → I → ℂ
  | [], _, _ => 1
  | h::t, xy, i => monomial t xy.1 i * phase xy.2 ^ h.powers i

def anchor : List (Arc I D) → I → ℂ
  | [], _ => 1
  | h::t, i => anchor t i * h.witness ^ h.powers i

def evalBox (s : List (Arc I D)) (a : I → ℂ) (x : Coordinates s) : ℂ :=
  ∑ i, a i * monomial s x i

def witnessValue (s : List (Arc I D)) (a : I → ℂ) : ℂ := ∑ i, a i * anchor s i

omit [Fintype I] in
theorem measurable_monomial (s : List (Arc I D)) (i : I) : Measurable (fun x => monomial s x i) := by
  induction s with
  | nil => exact measurable_const
  | cons h t ih =>
    change Measurable (fun xy : Coordinates t × ℝ => monomial t xy.1 i * phase xy.2 ^ h.powers i)
    have hphase : Continuous phase := by unfold phase; fun_prop
    exact (ih.comp measurable_fst).mul ((hphase.measurable.comp measurable_snd).pow_const _)

theorem measurable_evalBox (s : List (Arc I D)) (a : I → ℂ) : Measurable (evalBox s a) :=
  Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_monomial s i))

def boxFactor (s : List (Arc I D)) (c : ℝ) : ℝ :=
  (s.map (fun h => 1+h.factor+h.factor/(c-1/2))).prod

omit [Fintype I] in
theorem one_le_boxFactor (s : List (Arc I D)) {c : ℝ} (hc : 1/2 < c) : 1 ≤ boxFactor s c := by
  induction s with
  | nil => simp [boxFactor]
  | cons h t ih =>
    change 1 ≤ (1+h.factor+h.factor/(c-1/2))*boxFactor t c
    have hA := h.factor_ge_one
    have hpos : 0 ≤ h.factor/(c-1/2) := div_nonneg (by linarith) (sub_nonneg.mpr hc.le)
    exact one_le_mul_of_one_le_of_one_le (by linarith) ih

/-- Uniform, continuous, independent angles. A finite sum of monomials with per-variable
degree at most D satisfies this bound for every fixed phase witness, including witnesses outside
the sampling box. A Laurent shift has unit modulus and leaves the event invariant. -/
theorem trigonometric_box_small_ball (s : List (Arc I D)) (a : I → ℂ)
    (c : ℝ) (hc : 1/2 < c) (j : ℕ) :
    (boxLaw s).real {x | ‖evalBox s a x‖ < ‖witnessValue s a‖*((1/2 : ℝ)^D)^j} ≤
      boxFactor s c * c^j := by
  induction s generalizing a j with
  | nil =>
    have hle : ((1/2 : ℝ)^D)^j ≤ 1 := pow_le_one₀ (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
    have hempty : {x : Coordinates ([] : List (Arc I D)) | ‖evalBox [] a x‖ <
        ‖witnessValue ([] : List (Arc I D)) a‖*((1/2 : ℝ)^D)^j} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, notMem_empty, iff_false, not_lt]
      exact mul_le_of_le_one_right (norm_nonneg _) hle
    rw [hempty]
    simp only [measureReal_empty, boxFactor, List.map_nil, List.prod_nil, one_mul]
    exact pow_nonneg (by linarith) j
  | cons h t ih =>
    let b := fun i => a i * h.witness ^ h.powers i
    have hw : witnessValue (h::t) a = witnessValue t b := by
      unfold witnessValue
      apply Finset.sum_congr rfl
      intro i _
      dsimp [anchor,b]; ring
    have hs (x : Coordinates t) (l : ℕ) :
        h.law.real {y | ‖evalBox (h::t) a (x,y)‖ < ((1/2:ℝ)^D)^l * ‖evalBox t b x‖} ≤
        h.factor*(1/2:ℝ)^l := by
      let p : Polynomial ℂ := ∑ i, Polynomial.C (a i * monomial t x i) * Polynomial.X^h.powers i
      have hd : p.natDegree ≤ D := Polynomial.natDegree_sum_le_of_forall_le _ _
        (fun i _ => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (h.degree i))
      have he (z : ℂ) : p.eval z = ∑ i, a i * monomial t x i * z^h.powers i := by
        simp [p, Polynomial.eval_finset_sum]
      have hv : p.eval h.witness = evalBox t b x := by
        rw [he]; unfold evalBox
        apply Finset.sum_congr rfl
        intro i _
        dsimp [b]; ring
      have ht (y : ℝ) : p.eval (phase y) = evalBox (h::t) a (x,y) := by
        rw [he]; unfold evalBox
        apply Finset.sum_congr rfl
        intro i _
        dsimp [monomial]; ring
      simpa only [ht, hv] using h.relative_tail p hd l
    rw [hw]
    have hstep := tensor_step (boxLaw t) h.law (fun x => ‖evalBox t b x‖)
      (fun xy : Coordinates t × ℝ => ‖evalBox (h::t) a xy‖) (measurable_evalBox t b).norm
      (measurable_evalBox (h::t) a).norm ‖witnessValue t b‖ ((1/2:ℝ)^D) (1/2) c
      h.factor (boxFactor t c) (by positivity) (by norm_num) hc h.factor_ge_one
      (one_le_boxFactor _ hc) (fun i => by
        -- The induction statement is instantiated at every tolerance.
        exact ih b i) hs j
    rw [mul_comm (boxFactor t c) (1+h.factor+h.factor/(c-1/2))] at hstep
    exact hstep

end
end PeakedCircuits.SmallBall
end

-- Source module: PeakedCircuits.SmallBallCorollaries
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! From the dyadic estimate to arbitrary tolerances, simultaneous separation,
and polynomial exponents for logarithmic blocks. -/
namespace PeakedCircuits.SmallBall
open MeasureTheory Set
open scoped ENNReal Real BigOperators
noncomputable section

/-- The continuous relative small-ball bound, valid for all positive tolerances.
For D=2d this admits every exponent ν<1/(2d). -/
theorem box_relative_tail {I : Type} [Fintype I] {D : ℕ} (hD : 0 < D)
    (s : List (Arc I D)) (a : I → ℂ) (ν u : ℝ) (hν : 0 < ν) (he : (D:ℝ)*ν < 1)
    (hu : 0 < u) :
    (boxLaw s).real {x | ‖evalBox s a x‖ < ‖witnessValue s a‖*u} ≤
      boxFactor s (((1/2:ℝ)^D)^ν) * u^ν / (((1/2:ℝ)^D)^ν) := by
  let B : ℝ := (1/2:ℝ)^D
  let c : ℝ := B^ν
  have hB : 0 < B := by dsimp [B]; positivity
  have hB1 : B < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hD.ne'
  have hc0 : 0 < c := Real.rpow_pos_of_pos hB _
  have hc1 : c < 1 := Real.rpow_lt_one hB.le hB1 hν
  have hc : 1/2 < c := by
    dsimp [c,B]
    rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (1/2:ℝ))]
    simpa using (Real.rpow_lt_rpow_of_exponent_gt (by norm_num : 0 < (1/2:ℝ)) (by norm_num) he)
  change _ ≤ boxFactor s c * u^ν / c
  by_cases hu1 : u ≤ 1
  · obtain ⟨j, hj0, hj1⟩ := exists_nat_pow_near_of_lt_one hu hu1 hB hB1
    have hscale : c^j*c ≤ u^ν := by
      have h := Real.rpow_le_rpow (pow_nonneg hB.le (j+1)) hj0.le hν.le
      rwa [← Real.rpow_natCast_mul hB.le, mul_comm (↑(j+1) : ℝ) ν,
        Real.rpow_mul_natCast hB.le, pow_succ] at h
    apply (measureReal_mono (μ := boxLaw s) _).trans
      ((trigonometric_box_small_ball s a c hc j).trans _)
    · exact fun x hx => (show ‖evalBox s a x‖ < _ from hx).trans_le
        (mul_le_mul_of_nonneg_left hj1 (norm_nonneg _))
    · apply (le_div_iff₀ hc0).mpr
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hscale (by linarith [one_le_boxFactor s hc])
  · apply ((measureReal_mono (subset_univ _) (μ := boxLaw s)).trans (by simp : (boxLaw s).real univ ≤ 1)).trans
    apply (le_div_iff₀ hc0).mpr
    have h := one_le_mul_of_one_le_of_one_le (one_le_boxFactor s hc)
      (Real.one_le_rpow (le_of_not_ge hu1) hν.le)
    linarith

/-- A common witness mass can be used for every row. All rows are evaluated at
the same random angles; the union bound requires no independence between rows. -/
theorem simultaneous_box_tail {I S : Type} [Fintype I] [Fintype S] {D : ℕ} (hD : 0 < D)
    (s : List (Arc I D)) (a : S → I → ℂ) (ν u W : ℝ) (hν : 0 < ν)
    (he : (D:ℝ)*ν < 1) (hu : 0 < u) (hW : 0 < W)
    (hw : ∀ z, W ≤ ‖witnessValue s (a z)‖) :
    (boxLaw s).real {x | ∃ z, ‖evalBox s (a z) x‖ < u} ≤
      Fintype.card S * (boxFactor s (((1/2:ℝ)^D)^ν) * (u/W)^ν / (((1/2:ℝ)^D)^ν)) := by
  classical
  calc
    _ ≤ ∑ z : S, (boxLaw s).real {x | ‖evalBox s (a z) x‖ < u} := by
      convert measureReal_iUnion_fintype_le (μ := boxLaw s) (fun z : S => {x | ‖evalBox s (a z) x‖ < u}) using 2
      ext x; simp
    _ ≤ ∑ _z : S, boxFactor s (((1/2:ℝ)^D)^ν) * (u/W)^ν / (((1/2:ℝ)^D)^ν) := by
      apply Finset.sum_le_sum
      intro z _
      apply (measureReal_mono (μ := boxLaw s) _).trans
        (box_relative_tail hD s (a z) ν (u/W) hν he (div_pos hu hW))
      intro x hx
      apply (show ‖evalBox s (a z) x‖ < u from hx).trans_le
      calc
        u = W*(u/W) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (hw z) (div_nonneg hu.le hW.le)
    _ = _ := by simp

/-- Final finite-size calculation: a per-block prefactor at most L^b and b ≤ C log n
give the stated exceptional probability for Aν ≥ t+C log L. -/
theorem log_block_exponent (n L C t A ν : ℝ) (b : ℕ) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hb : (b:ℝ) ≤ C * Real.log n) (hA : t+C*Real.log L ≤ A*ν) :
    L^b * (n^(-A))^ν ≤ n^(-t) := by
  have hn0 : 0 < n := by linarith
  have hL0 : 0 < L := by linarith
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hL0, ← Real.rpow_mul hn0.le,
    Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hn0, ← Real.exp_add, Real.exp_le_exp]
  have hlogL := Real.log_nonneg hL
  have hlogn := Real.log_nonneg hn
  nlinarith [mul_le_mul_of_nonneg_left hb hlogL, mul_le_mul_of_nonneg_left hA hlogn]

end
end PeakedCircuits.SmallBall
end

-- Source module: PeakedCircuits.SmallBallSlices
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace PeakedCircuits.SmallBall
open MeasureTheory Set
open scoped BigOperators Real ENNReal
noncomputable section

/-- A real statistic on a box. Freezing coordinates leaves a measurable
statistic and, in the last variable, the modulus of a bounded-degree polynomial on the circle.
The fixed coordinates range over all of ℝ, including witness angles outside their sampling intervals. -/
def SlicePolynomial {D : ℕ} : (s : List (Arc Unit D)) → (Coordinates s → ℝ) → Prop
  | [], _ => True
  | _::t, f => Measurable f ∧
      (∀ x : Coordinates t, ∃ p : Polynomial ℂ, p.natDegree ≤ D ∧
        ∀ y : ℝ, f (x,y) = ‖p.eval (phase y)‖) ∧
      ∀ y : ℝ, SlicePolynomial t (fun x => f (x,y))

private theorem slice_measurable {D : ℕ} (s : List (Arc Unit D)) (f : Coordinates s → ℝ)
    (hf : SlicePolynomial s f) : Measurable f := by
  cases s with
  | nil =>
    have he : f = fun _ => f () := funext (fun x : Unit => by cases x; rfl)
    rw [he]; exact measurable_const
  | cons h t => exact hf.1

theorem slice_dyadic_bound {D : ℕ} (s : List (Arc Unit D)) (f : Coordinates s → ℝ)
    (hf : SlicePolynomial s f) (w : Coordinates s) (hW : 0 ≤ f w)
    (c : ℝ) (hc : 1/2 < c) (j : ℕ) :
    (boxLaw s).real {x | f x < f w * ((1/2:ℝ)^D)^j} ≤ boxFactor s c*c^j := by
  induction s generalizing j with
  | nil =>
    have hx : ∀ x : Coordinates ([] : List (Arc Unit D)), x = w := fun x => @Subsingleton.elim Unit inferInstance x w
    have he : {x | f x < f w * ((1/2:ℝ)^D)^j} = ∅ := by
      ext x; simp only [mem_setOf_eq, notMem_empty, iff_false, not_lt, hx x]
      exact mul_le_of_le_one_right hW (pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
    rw [he]; simp [boxFactor, pow_nonneg (show 0 ≤ c by linarith) j]
  | cons h t ih =>
    let g := fun x : Coordinates t => f (x,w.2)
    have hs (x : Coordinates t) (l : ℕ) :
        h.law.real {y | f (x,y) < ((1/2:ℝ)^D)^l*g x} ≤ h.factor*(1/2:ℝ)^l := by
      obtain ⟨p,hd,he⟩ := hf.2.1 x
      let h' := {h with witness := phase w.2, unit := norm_phase _}
      have hh := h'.relative_tail p hd l
      change h.law.real {y | ‖p.eval (phase y)‖ < _*‖p.eval (phase w.2)‖} ≤ h.factor*_ at hh
      simpa only [g,he] using hh
    have hz := tensor_step (boxLaw t) h.law g f (slice_measurable t g (hf.2.2 w.2)) hf.1
      (f w) ((1/2:ℝ)^D) (1/2) c h.factor (boxFactor t c) (by positivity) (by norm_num)
      hc h.factor_ge_one (one_le_boxFactor t hc) (fun i => ih g (hf.2.2 w.2) w.1 hW i) hs j
    rw [mul_comm (boxFactor t c) (1+h.factor+h.factor/(c-1/2))] at hz
    exact hz

/-- Arbitrary tolerance form of the separately polynomial result. -/
theorem slice_relative_tail {D : ℕ} (hD : 0 < D) (s : List (Arc Unit D)) (f : Coordinates s → ℝ)
    (hf : SlicePolynomial s f) (w : Coordinates s) (hW : 0 ≤ f w)
    (ν u : ℝ) (hν : 0 < ν) (he : (D:ℝ)*ν < 1) (hu : 0 < u) :
    (boxLaw s).real {x | f x < f w*u} ≤
      boxFactor s (((1/2:ℝ)^D)^ν) * u^ν / (((1/2:ℝ)^D)^ν) := by
  let B : ℝ := (1/2:ℝ)^D
  let c : ℝ := B^ν
  have hB : 0 < B := by dsimp [B]; positivity
  have hB1 : B < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hD.ne'
  have hc0 : 0 < c := Real.rpow_pos_of_pos hB _
  have hc1 : c < 1 := Real.rpow_lt_one hB.le hB1 hν
  have hc : 1/2 < c := by
    dsimp [c,B]; rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (1/2:ℝ))]
    simpa using (Real.rpow_lt_rpow_of_exponent_gt (by norm_num : 0 < (1/2:ℝ)) (by norm_num) he)
  change _ ≤ boxFactor s c * u^ν / c
  by_cases hu1 : u ≤ 1
  · obtain ⟨j,h0,h1⟩ := exists_nat_pow_near_of_lt_one hu hu1 hB hB1
    have hscale : c^j*c ≤ u^ν := by
      have h := Real.rpow_le_rpow (pow_nonneg hB.le (j+1)) h0.le hν.le
      rwa [← Real.rpow_natCast_mul hB.le, mul_comm (↑(j+1) : ℝ) ν, Real.rpow_mul_natCast hB.le, pow_succ] at h
    apply (measureReal_mono (μ := boxLaw s) _).trans ((slice_dyadic_bound s f hf w hW c hc j).trans _)
    · exact fun x hx => (show f x < _ from hx).trans_le (mul_le_mul_of_nonneg_left h1 hW)
    · apply (le_div_iff₀ hc0).mpr
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hscale (by linarith [one_le_boxFactor s hc])
  · apply ((measureReal_mono (subset_univ _) (μ := boxLaw s)).trans (by simp : (boxLaw s).real univ ≤ 1)).trans
    apply (le_div_iff₀ hc0).mpr
    have := one_le_mul_of_one_le_of_one_le (one_le_boxFactor s hc) (Real.one_le_rpow (le_of_not_ge hu1) hν.le)
    linarith

end
end PeakedCircuits.SmallBall
end

-- Source module: PeakedCircuits.AngleDegree
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! Fourier degree in one original angle. The variable is the doubled single-qubit angle
or half a controlled-phase angle. The determinant involves four joint probabilities. -/
namespace PeakedCircuits.AngleDegree
open PeakedCircuits.SmallBall
open scoped BigOperators ComplexConjugate
noncomputable section

/-- A Laurent polynomial supported on [-k,k], after multiplication by z^k. -/
def Band (k : ℕ) (f : ℝ → ℂ) : Prop := ∃ p : Polynomial ℂ, p.natDegree ≤ 2*k ∧
  ∀ t, phase t ^ k * f t = p.eval (phase t)

theorem Band.const (k : ℕ) (a : ℂ) : Band k (fun _ => a) := by
  refine ⟨Polynomial.C a * Polynomial.X^k,
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega), ?_⟩
  intro t; rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X, mul_comm]

theorem Band.add {k : ℕ} {f g : ℝ → ℂ} (hf : Band k f) (hg : Band k g) : Band k (fun t => f t+g t) := by
  obtain ⟨p,hp,he⟩ := hf; obtain ⟨q,hq,he'⟩ := hg
  exact ⟨p+q, Polynomial.natDegree_add_le_of_degree_le hp hq,
    fun t => by rw [mul_add,he,he',Polynomial.eval_add]⟩

theorem Band.sub {k : ℕ} {f g : ℝ → ℂ} (hf : Band k f) (hg : Band k g) : Band k (fun t => f t-g t) := by
  obtain ⟨p,hp,he⟩ := hf; obtain ⟨q,hq,he'⟩ := hg
  exact ⟨p-q, (Polynomial.natDegree_sub_le _ _).trans (max_le hp hq),
    fun t => by rw [mul_sub,he,he',Polynomial.eval_sub]⟩

theorem Band.mul {k l : ℕ} {f g : ℝ → ℂ} (hf : Band k f) (hg : Band l g) :
    Band (k+l) (fun t => f t*g t) := by
  obtain ⟨p,hp,he⟩ := hf; obtain ⟨q,hq,he'⟩ := hg
  refine ⟨p*q, (Polynomial.natDegree_mul_le (p := p) (q := q)).trans (by omega), ?_⟩
  intro t; rw [Polynomial.eval_mul, ←he, ←he', pow_add]; ring

theorem Band.scale {k : ℕ} (a : ℂ) {f : ℝ → ℂ} (hf : Band k f) : Band k (fun t => a*f t) := by
  simpa only [Nat.zero_add] using (Band.const 0 a).mul hf

theorem Band.enlarge {k l : ℕ} (h : k ≤ l) {f : ℝ → ℂ} (hf : Band k f) : Band l f := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using hf.mul (Band.const r 1)

theorem Band.sum {k : ℕ} {I : Type*} (s : Finset I) (f : I → ℝ → ℂ)
    (h : ∀ i ∈ s, Band k (f i)) : Band k (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Band.const k 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun i hi => h i (by simp [hi])))

theorem Band.modulus {k D : ℕ} (hd : 2*k ≤ D) {f : ℝ → ℂ} (h : Band k f) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ D ∧ ∀ t, ‖f t‖ = ‖p.eval (phase t)‖ := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp.trans hd,fun t => by rw [←he,norm_mul,norm_pow,norm_phase,one_pow,one_mul]⟩

private theorem phase_add (a b : ℝ) : phase (a+b) = phase a*phase b := by
  simp [phase, add_mul, Complex.exp_add]
private theorem phase_neg_mul (a : ℝ) : phase a * phase (-a) = 1 := by
  rw [←phase_add]; simp [phase]

private theorem band_pos : Band 1 phase := by
  refine ⟨Polynomial.X^2,by simp,fun t => by simp [sq]⟩
private theorem band_neg : Band 1 (fun t => phase (-t)) := by
  exact ⟨1,by simp,fun t => by simpa using phase_neg_mul t⟩

/-- Direction of this original angle in the doubled compiled gate angle. -/
inductive Direction | fixed | plus | minus deriving DecidableEq

def order : Direction → ℕ | .fixed => 0 | .plus | .minus => 1
def angle (offset : ℝ) (d : Direction) (t : ℝ) : ℝ := match d with
  | .fixed => offset
  | .plus => offset+t/2
  | .minus => offset-t/2

theorem band_phase_double (o : ℝ) (d : Direction) :
    Band (order d) (fun t => phase (2*angle o d t)) ∧
    Band (order d) (fun t => phase (-(2*angle o d t))) := by
  cases d with
  | fixed => exact ⟨Band.const 0 (phase (2*o)),Band.const 0 (phase (-(2*o)))⟩
  | plus =>
    have h (t : ℝ) : 2*angle o .plus t = 2*o+t := by dsimp [angle]; ring
    simp only [h, neg_add_rev, phase_add,order]
    exact ⟨band_pos.scale _,by simpa [mul_comm] using band_neg.scale (phase (-(2*o)))⟩
  | minus =>
    have h (t : ℝ) : 2*angle o .minus t = 2*o+(-t) := by dsimp [angle]; ring
    simp only [h, neg_add_rev,neg_neg,phase_add,order]
    exact ⟨band_neg.scale _,by simpa [mul_comm] using band_pos.scale (phase (-(2*o)))⟩

/-- The three scalar coefficients of a conjugated density matrix. -/
theorem band_channel_factors (o : ℝ) (d : Direction) :
    Band (order d) (fun t => ((Real.cos (angle o d t) : ℂ)^2)) ∧
    Band (order d) (fun t => ((Real.sin (angle o d t) : ℂ)^2)) ∧
    Band (order d) (fun t => Complex.I*(Real.sin (angle o d t) : ℂ)*(Real.cos (angle o d t) : ℂ)) := by
  obtain ⟨hpos,hneg⟩ := band_phase_double o d
  have forms (x : ℝ) :
      (Real.cos x : ℂ)^2 = (1/4:ℂ)*(2+(phase (2*x)+phase (-(2*x)))) ∧
      (Real.sin x : ℂ)^2 = (1/4:ℂ)*(2-(phase (2*x)+phase (-(2*x)))) ∧
      Complex.I*(Real.sin x : ℂ)*(Real.cos x : ℂ) = (1/4:ℂ)*(phase (2*x)-phase (-(2*x))) := by
    have hp (a : ℝ) : phase a = (Real.cos a : ℂ)+(Real.sin a : ℂ)*Complex.I := by
      simp [phase, Complex.exp_mul_I]
    simp only [hp, Real.cos_neg, Real.sin_neg,Real.cos_two_mul,Real.sin_two_mul,
      Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_one,
      Complex.ofReal_ofNat]
    have hsc : (Real.sin x : ℂ)^2 + (Real.cos x : ℂ)^2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq x
    constructor
    · ring
    constructor
    · linear_combination hsc
    · ring
  constructor
  · simpa only [(forms _).1] using ((Band.const (order d) 2).add (hpos.add hneg)).scale (1/4)
  constructor
  · simpa only [(forms _).2.1] using ((Band.const (order d) 2).sub (hpos.add hneg)).scale (1/4)
  · simpa only [(forms _).2.2] using (hpos.sub hneg).scale (1/4)

end
end PeakedCircuits.AngleDegree
end

-- Source module: PeakedCircuits.Decoding
section

open scoped BigOperators

namespace PeakedCircuits.Decoding

def complement {V : Type*} (y : V → Bool) : V → Bool := fun v => !y v

def weight {V : Type*} [Fintype V] (y : V → Bool) : ℕ :=
  ∑ v, if y v then 1 else 0

def syndrome {V : Type*} (root : V) (y : V → Bool) : V → Bool :=
  fun v => xor (y root) (y v)

private theorem xor_rectangle (a b c d : Bool) (h : xor a b = xor c d) :
    xor a c = xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- The (b-1) non-root coordinates of the rooted syndrome encode the same
information as the pair checks on a spanning tree. -/
theorem same_connected_pair_checks {V : Type*} (edge : V → V → Prop)
    (root : V) (hconn : ∀ v, Relation.ReflTransGen edge root v) (x y : V → Bool)
    (hcheck : ∀ a b, edge a b → xor (x a) (x b) = xor (y a) (y b)) :
    syndrome root x = syndrome root y := by
  funext v
  have he (a b : V) (h : edge a b) : xor (x a) (y a) = xor (x b) (y b) := by
    exact xor_rectangle (x a) (x b) (y a) (y b) (hcheck a b h)
  have hv : ∀ v, Relation.ReflTransGen edge root v →
      xor (x root) (y root) = xor (x v) (y v) := by
    intro v hv
    induction hv with
    | refl => rfl
    | tail _ hab ih => exact ih.trans (he _ _ hab)
  exact xor_rectangle (x root) (y root) (x v) (y v) (hv v (hconn v))

theorem syndrome_eq_or_complement {V : Type*} (root : V) (y : V → Bool) :
    syndrome root y = y ∨ complement (syndrome root y) = y := by
  cases hy : y root
  · left
    funext v
    simp [syndrome, hy]
  · right
    funext v
    cases h : y v <;> simp [syndrome, complement, hy, h]

theorem weight_complement {V : Type*} [Fintype V] (y : V → Bool) :
    weight y + weight (complement y) = Fintype.card V := by
  unfold weight complement
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _v : V, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro v _
      cases y v <;> rfl
    _ = _ := by simp

/-- Choose a minimum-weight representative. At a tie choose the root-zero one. -/
def decode {V : Type*} [Fintype V] (s : V → Bool) : V → Bool :=
  if weight s ≤ weight (complement s) then s else complement s

theorem failure_requires_half {V : Type*} [Fintype V] (root : V) (y : V → Bool)
    (hfail : decode (syndrome root y) ≠ y) : Fintype.card V ≤ 2 * weight y := by
  have ht := weight_complement (syndrome root y)
  rcases syndrome_eq_or_complement root y with hs | hs
  · have hl : ¬weight (syndrome root y) ≤ weight (complement (syndrome root y)) := by
      intro hl
      exact hfail ((if_pos hl).trans hs)
    rw [hs] at ht hl
    omega
  · by_cases hl : weight (syndrome root y) ≤ weight (complement (syndrome root y))
    · rw [hs] at ht hl
      omega
    · exact False.elim (hfail ((if_neg hl).trans hs))

def addMask {V : Type*} (x y : V → Bool) : V → Bool :=
  fun v => xor (x v) (y v)

theorem weight_addMask {V : Type*} [Fintype V] (x y : V → Bool) :
    weight (addMask x y) ≤ weight x + weight y := by
  unfold weight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  unfold addMask
  cases x v <;> cases y v <;> decide

def combinedMask {V : Type*} : List (V → Bool) → V → Bool
  | [] => fun _ => false
  | mask :: masks => addMask mask (combinedMask masks)

theorem weight_combinedMask {V : Type*} [Fintype V] (masks : List (V → Bool)) (d : ℕ)
    (h : ∀ mask ∈ masks, weight mask ≤ d) : weight (combinedMask masks) ≤ d * masks.length := by
  induction masks with
  | nil => simp [combinedMask, weight]
  | cons mask masks ih =>
    have hm := h mask (by simp)
    have hs := ih (fun mask' hm' => h mask' (by simp [hm']))
    have hadd := weight_addMask mask (combinedMask masks)
    simp only [combinedMask, List.length_cons, Nat.mul_succ]
    omega

/-- Two-qubit Pauli rotations affect at most four faces per selected term. -/
theorem failure_requires_b_over_eight_faults {V : Type*} [Fintype V] (root : V)
    (masks : List (V → Bool)) (hm : ∀ mask ∈ masks, weight mask ≤ 4)
    (hf : decode (syndrome root (combinedMask masks)) ≠ combinedMask masks) :
    Fintype.card V ≤ 8 * masks.length := by
  have h₁ := failure_requires_half root (combinedMask masks) hf
  have h₂ := weight_combinedMask masks 4 hm
  omega

/-- Sum the projected amplitudes of all potentially failing paths, then square. -/
theorem coherent_mass_bound {E : Type*} (paths : Finset E) (amp : E → ℝ) (a p : ℝ)
    (hamp : ∀ e ∈ paths, 0 ≤ amp e ∧ amp e ≤ a)
    (hp : p ≤ (∑ e ∈ paths, amp e) ^ 2) :
    p ≤ (paths.card * a) ^ 2 := by
  have hn : 0 ≤ ∑ e ∈ paths, amp e := Finset.sum_nonneg (fun x hx => (hamp x hx).1)
  have hsum : ∑ e ∈ paths, amp e ≤ paths.card * a := by
    simpa using Finset.sum_le_sum (fun x hx => (hamp x hx).2)
  exact hp.trans (pow_le_pow_left₀ hn hsum 2)

end PeakedCircuits.Decoding
end

-- Source module: PeakedCircuits.MeanTest
section

open scoped BigOperators

namespace PeakedCircuits.MeanTest

/-- The result of one independent Pauli coin on two public checks. -/
structure Fault where
  probability : ℝ
  flipsFirst : Bool
  flipsSecond : Bool
  probability_nonneg : 0 ≤ probability
  probability_le_one : probability ≤ 1

def parityFactor (p : ℝ) (flip : Bool) : ℝ := if flip then 1 - 2 * p else 1

/-- Sum over the two outcomes of each independent coin. The ideal parity is +1. -/
def parityMean (flips : Fault → Bool) : List Fault → ℝ
  | [] => 1
  | e :: es =>
    (1 - e.probability) * parityMean flips es +
      e.probability * (if flips e then -parityMean flips es else parityMean flips es)

theorem parityMean_cons (flips : Fault → Bool) (e : Fault) (es : List Fault) :
    parityMean flips (e :: es) =
      parityFactor e.probability (flips e) * parityMean flips es := by
  simp only [parityMean, parityFactor]
  split <;> ring

theorem parityMean_product (flips : Fault → Bool) (es : List Fault) :
    parityMean flips es = (es.map (fun e => parityFactor e.probability (flips e))).prod := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [parityMean_cons, ih, List.map_cons, List.prod_cons]

theorem coin_parity_inequality (e : Fault) :
    |parityFactor e.probability e.flipsFirst| * |parityFactor e.probability e.flipsSecond| ≤
      |parityFactor e.probability (xor e.flipsFirst e.flipsSecond)| := by
  have h : |1 - 2 * e.probability| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [e.probability_nonneg, e.probability_le_one]
  cases e.flipsFirst <;> cases e.flipsSecond <;> simp [parityFactor]
  simpa using mul_le_one₀ h (abs_nonneg (1 - 2 * e.probability)) h

/-- The independent-error constraint from Lemma (pauli-no-anticorrelation). -/
theorem independent_parity_inequality (es : List Fault) :
    |parityMean Fault.flipsFirst es| * |parityMean Fault.flipsSecond es| ≤
      |parityMean (fun e => xor e.flipsFirst e.flipsSecond) es| := by
  induction es with
  | nil => simp [parityMean]
  | cons e es ih =>
    simp only [parityMean_cons, abs_mul]
    rw [mul_mul_mul_comm]
    exact mul_le_mul (coin_parity_inequality e) ih
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)

/-- If the coherent means violate the parity constraint by Δ, a spoofer's
three means cannot all be closer than Δ/3. The statement uses absolute means. -/
theorem three_mean_gap (p₁ p₂ p₁₂ q₁ q₂ q₁₂ d : ℝ)
    (hp₁ : |p₁| ≤ 1) (hq₂ : |q₂| ≤ 1)
    (hineq : |q₁| * |q₂| ≤ |q₁₂|)
    (h₁ : |p₁ - q₁| ≤ d) (h₂ : |p₂ - q₂| ≤ d) (h₁₂ : |p₁₂ - q₁₂| ≤ d) :
    |p₁| * |p₂| - |p₁₂| ≤ 3 * d := by
  have diff_of_diff {a b : ℝ} (h : |a - b| ≤ d) : |a| - |b| ≤ d := by
    have hv := abs_add_le (a - b) b
    rw [sub_add_cancel] at hv
    linarith
  have hq₁₂p := diff_of_diff (a := q₁₂) (b := p₁₂) (by rwa [abs_sub_comm])
  have hd : 0 ≤ d := (abs_nonneg _).trans h₁
  have ha : |p₁| * (|p₂| - |q₂|) ≤ d := by
    calc
      _ ≤ |p₁| * d := mul_le_mul_of_nonneg_left (diff_of_diff h₂) (abs_nonneg _)
      _ ≤ d := by simpa using mul_le_mul_of_nonneg_right hp₁ hd
  have hb : (|p₁| - |q₁|) * |q₂| ≤ d := by
    calc
      _ ≤ d * |q₂| := mul_le_mul_of_nonneg_right (diff_of_diff h₁) (abs_nonneg _)
      _ ≤ d := by simpa using mul_le_mul_of_nonneg_left hq₂ hd
  linarith

/-- The two local stabilizer witnesses and a uniform remainder imply the
numeric constant in Eq. (main-uniform-mean-gap). -/
theorem two_witness_mean_gap (ε a b c d gap err : ℝ)
    (hε : 0 ≤ ε) (ha : ε / 4 ≤ a) (hb : ε / 4 ≤ b)
    (hc : ε / 4 ≤ c) (hd : ε / 4 ≤ d)
    (hexpand : 4 * (a * b + c * d) - err ≤ gap) (herr : err ≤ ε^2 / 4) :
    ε ^ 2 / 4 ≤ gap := by
  have he : 0 ≤ ε / 4 := by positivity
  have h₀ := mul_le_mul ha hb he (le_trans he ha)
  have h₁ := mul_le_mul hc hd he (le_trans he hc)
  nlinarith

/-- Any nonnegative normalized weighting of an accepted pool must give
positive weight to at least one proposal at or below the target score. -/
theorem pool_contains_low_score {Ω : Type*} (pool : Finset Ω) (w score : Ω → ℝ)
    (hw : ∀ x ∈ pool, 0 ≤ w x) (hsum : ∑ x ∈ pool, w x = 1)
    (c : ℝ) (hpass : ∑ x ∈ pool, w x * score x ≤ c) :
    ∃ x ∈ pool, 0 < w x ∧ score x ≤ c := by
  classical
  by_contra! hnone
  have hterm (x : Ω) (hx : x ∈ pool) : w x * c ≤ w x * score x := by
    rcases eq_or_lt_of_le (hw x hx) with hz | hp
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_left (hnone x hx hp).le hp.le
  have hwitness : ∃ x ∈ pool, 0 < w x := by
    by_contra! h
    have hz : ∑ x ∈ pool, w x = 0 :=
      Finset.sum_eq_zero (fun x hx => le_antisymm (h x hx) (hw x hx))
    linarith
  obtain ⟨y, hy, hyw⟩ := hwitness
  have hstrict : ∑ x ∈ pool, w x * c < ∑ x ∈ pool, w x * score x :=
    Finset.sum_lt_sum hterm ⟨y, hy, mul_lt_mul_of_pos_left (hnone y hy hyw) hyw⟩
  rw [← Finset.sum_mul, hsum, one_mul] at hstrict
  linarith

/-- Exact normalized importance weighting on the finite support of the experiment. -/
theorem exact_reweighting {Ω : Type*} (s : Finset Ω) (P Q f : Ω → ℝ)
    (hnorm : ∑ x ∈ s, P x = 1) (habs : ∀ x ∈ s, Q x = 0 → P x = 0) :
    (∑ x ∈ s, Q x * (P x / Q x) * f x) / (∑ x ∈ s, Q x * (P x / Q x)) =
      ∑ x ∈ s, P x * f x := by
  have he (x : Ω) (hx : x ∈ s) : Q x * (P x / Q x) = P x := by
    by_cases hz : Q x = 0
    · simp [hz, habs x hx hz]
    · field_simp
  have hd : ∑ x ∈ s, Q x * (P x / Q x) = 1 :=
    (Finset.sum_congr rfl he).trans hnorm
  rw [hd, div_one]
  exact Finset.sum_congr rfl (fun x hx => by rw [he x hx])

end PeakedCircuits.MeanTest
end

-- Source module: PeakedCircuits.FiniteProbability
section

open scoped BigOperators

namespace PeakedCircuits.FiniteProbability

noncomputable section

def eventMass {Ω : Type*} [Fintype Ω] (law : Ω → ℝ) (event : Ω → Prop)
    [DecidablePred event] : ℝ := ∑ ω, if event ω then law ω else 0

/-- Finite union bound in the form needed for adversarial acceptance events. -/
theorem union_bound {Ω I : Type*} [Fintype Ω] [Fintype I]
    (law : Ω → ℝ) (hn : ∀ ω, 0 ≤ law ω)
    (accept : Ω → Prop) [DecidablePred accept]
    (bad : I → Ω → Prop) [∀ i, DecidablePred (bad i)]
    (hcover : ∀ ω, accept ω → ∃ i, bad i ω) :
    eventMass law accept ≤ ∑ i, eventMass law (bad i) := by
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  by_cases ha : accept ω
  · obtain ⟨i, hi⟩ := hcover ω ha
    rw [if_pos ha]
    calc
      law ω = (if bad i ω then law ω else 0) := (if_pos hi).symm
      _ ≤ _ := Finset.single_le_sum (f := fun j : I => if bad j ω then law ω else 0)
        (fun j _ => by
          change 0 ≤ (if bad j ω then law ω else 0)
          split <;> simp [hn ω]) (Finset.mem_univ i)
  · rw [if_neg ha]
    exact Finset.sum_nonneg (fun j _ => by split <;> simp [hn ω])

/-- Proposition (reweighted-pauli-exponential-cost), after the
single-proposal Hoeffding bound is supplied. The weights and the acceptance
event may both depend on the entire proposal pool. -/
theorem reweighting_proposal_bound {Ω X : Type*} [Fintype Ω]
    (T m : ℕ) (ε : ℝ) (law : Ω → ℝ) (hn : ∀ ω, 0 ≤ law ω)
    (proposal : Ω → Fin T → X) (score : X → ℝ) (w : Ω → Fin T → ℝ)
    (accept : Ω → Prop) [DecidablePred accept]
    (hw : ∀ ω i, 0 ≤ w ω i) (hnorm : ∀ ω, ∑ i, w ω i = 1)
    (hpass : ∀ ω, accept ω → ∑ i, w ω i * score (proposal ω i) ≤ -(ε^2 / 8))
    (hrare : ∀ i : Fin T, eventMass law (fun ω => score (proposal ω i) ≤ -(ε^2 / 8)) ≤
       Real.exp (-(m : ℝ) * ε^4 / 128)) :
    eventMass law accept ≤ (T : ℝ) * Real.exp (-(m : ℝ) * ε^4 / 128) := by
  have hcover (ω : Ω) (ha : accept ω) :
      ∃ i : Fin T, score (proposal ω i) ≤ -(ε^2 / 8) := by
    obtain ⟨i, _, _, hi⟩ := MeanTest.pool_contains_low_score Finset.univ (w ω)
      (fun j => score (proposal ω j)) (fun i _ => hw ω i) (hnorm ω) _ (hpass ω ha)
    exact ⟨i, hi⟩
  calc
    _ ≤ ∑ i : Fin T, eventMass law (fun ω => score (proposal ω i) ≤ -(ε^2 / 8)) :=
      union_bound law hn accept _ hcover
    _ ≤ ∑ _i : Fin T, Real.exp (-(m : ℝ) * ε^4 / 128) :=
      Finset.sum_le_sum (fun i _ => hrare i)
    _ = _ := by simp

/-- Union step of the OffPeak random-angle argument. The small-ball
estimate for each syndrome enters as an explicit hypothesis. -/
theorem uniform_determinant_tail {Ω S : Type*} [Fintype Ω] [Fintype S]
    (law : Ω → ℝ) (hn : ∀ ω, 0 ≤ law ω) (det : Ω → S → ℝ)
    (u v : ℝ) (hsmall : ∀ s, eventMass law (fun ω => |det ω s| < u) ≤ v) :
    eventMass law (fun ω => ¬∀ s, u ≤ |det ω s|) ≤ Fintype.card S * v := by
  classical
  calc
    _ ≤ ∑ s, eventMass law (fun ω => |det ω s| < u) := by
      apply union_bound law hn
      intro ω h
      push_neg at h
      exact h
    _ ≤ ∑ _s : S, v := Finset.sum_le_sum (fun s _ => hsmall s)
    _ = _ := by simp

end

end PeakedCircuits.FiniteProbability
end

-- Source module: PeakedCircuits.Torus
section

/-! Square-torus local decoding in physical X-readout coordinates.
A phase Pauli translates a physical X-readout word. Each rotation is evaluated
as the sum of the untranslated and translated amplitudes. -/
noncomputable section
namespace PeakedCircuits.Torus
open PeakedCircuits.Decoding

abbrev Site (L : ℕ) := ZMod L × ZMod L
/-- False denotes a vertical edge and true denotes a horizontal edge. -/
abbrev Edge (L : ℕ) := Bool × Site L
abbrev Word (L : ℕ) := Edge L → Bool

def dx (L : ℕ) : Site L := (1, 0)
def dy (L : ℕ) : Site L := (0, 1)

def face {L : ℕ} (x : Word L) (v : Site L) : Bool :=
  (x (false,v) ^^ x (false,v + dx L)) ^^ (x (true,v) ^^ x (true,v + dy L))

theorem face_add {L : ℕ} (x y : Word L) (v : Site L) :
    face (addMask x y) v = (face x v ^^ face y v) := by
  simp only [face, addMask, Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

def single {L : ℕ} (e : Edge L) : Word L := fun q => decide (q = e)

/-- Incidence on both sides of a physical edge, with periodic coordinates.
The exclusive-or also handles coincident neighbors on a degenerate torus. -/
theorem single_face {L : ℕ} (dir : Bool) (u v : Site L) :
    face (single (dir,u)) v =
      (decide (v = u) ^^ decide (v = u - (if dir then dy L else dx L))) := by
  cases dir <;> simp [face, single, eq_sub_iff_add_eq]

inductive Fault (L : ℕ) where
  | singleZ (e : Edge L)
  | doubleZ (e f : Edge L)
  deriving DecidableEq

def Fault.mask {L : ℕ} : Fault L → Word L
  | .singleZ e => single e
  | .doubleZ e f => addMask (single e) (single f)

private theorem weight_indicator {α β : Type*} [Fintype α] [DecidableEq β]
    (v : α ↪ β) (u : β) : weight (fun f => decide (v f = u)) ≤ 1 := by
  classical
  by_cases h : ∃ i, v i = u
  · obtain ⟨i,rfl⟩ := h
    simp [weight, v.injective.eq_iff]
  · have hn (i : α) : v i ≠ u := fun h' => h ⟨_, h'⟩
    simp [weight, hn]

theorem single_flips_at_most_two {L : ℕ} {B : Type*} [Fintype B]
    (v : B ↪ Site L) (e : Edge L) : weight (fun i => face (single e) (v i)) ≤ 2 := by
  obtain ⟨dir,u⟩ := e
  simp_rw [single_face]
  exact (weight_addMask (fun i => decide (v i = u))
    (fun i => decide (v i = u - (if dir then dy L else dx L)))).trans
    (Nat.add_le_add (weight_indicator v _) (weight_indicator v _))

theorem fault_flips_at_most_four {L : ℕ} {B : Type*} [Fintype B]
    (v : B ↪ Site L) (g : Fault L) : weight (fun i => face g.mask (v i)) ≤ 4 := by
  cases g with
  | singleZ e => exact (single_flips_at_most_two v e).trans (by decide)
  | doubleZ e f =>
    simp_rw [Fault.mask, face_add]
    exact (weight_addMask (fun i => face (single e) (v i))
      (fun i => face (single f) (v i))).trans
      (Nat.add_le_add (single_flips_at_most_two v e) (single_flips_at_most_two v f))

def toggle {L : ℕ} (g : Fault L) : Word L ≃ Word L where
  toFun := addMask g.mask
  invFun := addMask g.mask
  left_inv x := by funext q; simp [addMask]
  right_inv x := by funext q; simp [addMask]

/-- A cut has zero parity on the boundary of each square. -/
def cut {L : ℕ} (a : Site L → Bool) : Word L :=
  fun ⟨dir,u⟩ => a u ^^ a (u + (if dir then dx L else dy L))

theorem face_cut {L : ℕ} (a : Site L → Bool) (u : Site L) : face (cut a) u = false := by
  simp [face,cut,add_assoc,add_comm,add_left_comm,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

/-- The physical X-readout Hilbert space. -/
abbrev State (L : ℕ) [NeZero L] := EuclideanSpace ℂ (Word L)

def permute {L : ℕ} [NeZero L] (g : Fault L) :
    State L ≃ₗᵢ[ℂ] State L := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (toggle g)

@[simp] theorem permute_apply {L : ℕ} [NeZero L] (g : Fault L) (ψ : State L) (x : Word L) :
    permute g ψ x = ψ (addMask g.mask x) := rfl

structure Gate (L : ℕ) where
  op : Fault L
  angle : ℝ

def rotate {L : ℕ} [NeZero L] (g : Gate L) : State L →ₗ[ℂ] State L :=
  (Real.cos g.angle : ℂ) • LinearMap.id +
  (Complex.I * (Real.sin g.angle : ℂ)) • (permute g.op).toLinearEquiv.toLinearMap

/-- Gates are listed in the order in which they act. -/
def circuit {L : ℕ} [NeZero L] : List (Gate L) → State L →ₗ[ℂ] State L
  | [] => LinearMap.id
  | g :: gs => (circuit gs).comp (rotate g)

/-- Keep just the physical X-readout amplitudes where the block decoder fails. -/
def failProject {L : ℕ} [NeZero L] {B : Type*} [Fintype B] (v : B ↪ Site L)
    (root : B) : State L →ₗ[ℂ] State L where
  toFun ψ := (WithLp.equiv 2 _).symm fun x =>
    if decode (syndrome root (fun i => face x (v i))) ≠ (fun i => face x (v i))
    then ψ x else 0
  map_add' u w := by ext x; change (if _ then u x + w x else 0) = _; split <;> simp_all
  map_smul' c u := by ext x; change (if _ then c * u x else 0) = _; split <;> simp_all

theorem failProject_contracts {L : ℕ} [NeZero L] {B : Type*} [Fintype B]
    (v : B ↪ Site L) (root : B) (ψ : State L) : ‖failProject v root ψ‖ ≤ ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro x _
  change ‖if _ then ψ x else 0‖ ^ 2 ≤ _
  split <;> simp

def supported {L : ℕ} [NeZero L] {B : Type*} (v : B ↪ Site L) (y : B → Bool)
    (ψ : State L) : Prop := ∀ x, ψ x ≠ 0 → (fun i => face x (v i)) = y

theorem supported_permute {L : ℕ} [NeZero L] {B : Type*} (v : B ↪ Site L) (y : B → Bool)
    (ψ : State L) (hψ : supported v y ψ) (g : Fault L) :
    supported v (addMask (fun i => face g.mask (v i)) y) (permute g ψ) := by
  intro x hx
  have h := hψ (addMask g.mask x) hx
  funext i
  have h' := congrFun h i
  simp only [face_add] at h'
  change face x (v i) = (face g.mask (v i) ^^ y i)
  rw [← h']
  simp

theorem failProject_eq_zero {L : ℕ} [NeZero L] {B : Type*} [Fintype B]
    (v : B ↪ Site L) (root : B) (y : B → Bool) (ψ : State L) (hψ : supported v y ψ)
    (hw : 2 * weight y < Fintype.card B) : failProject v root ψ = 0 := by
  ext x
  change (if _ then ψ x else 0) = 0
  by_cases hx : ψ x = 0
  · simp [hx]
  · rw [hψ x hx, if_neg]
    exact fun hf => (Nat.not_le_of_lt hw) (failure_requires_half root y hf)

/-- Uniform bound for every intermediate branch of the physical circuit:
r selected faults can change at most 4r face outcomes. This induction
allows arbitrary coherent interference and uses the actual failure projector. -/
theorem weighted_circuit_bound {L : ℕ} [NeZero L] {B : Type*} [Fintype B]
    (v : B ↪ Site L) (root : B) (δ : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (gs : List (Gate L)) (ht : ∀ g ∈ gs, |g.angle| ≤ δ ^ 8)
    (r : ℕ) (y : B → Bool) (ψ : State L)
    (hψ : supported v y ψ) (hy : weight y ≤ 4 * r) :
    δ ^ (8*r) * ‖failProject v root (circuit gs ψ)‖ ≤
      2 ^ gs.length * δ ^ Fintype.card B * ‖ψ‖ := by
  induction gs generalizing r y ψ with
  | nil =>
    simp only [circuit, LinearMap.id_coe, id_eq, List.length_nil, pow_zero, one_mul]
    by_cases h : Fintype.card B ≤ 8*r
    · exact mul_le_mul (pow_le_pow_of_le_one hδ hδ₁ h)
        (failProject_contracts v root ψ) (norm_nonneg _) (pow_nonneg hδ _)
    · rw [failProject_eq_zero v root y ψ hψ (by omega), norm_zero, mul_zero]
      positivity
  | cons g gs ih =>
    have ht' : ∀ j ∈ gs, |j.angle| ≤ δ ^ 8 := fun j hj => ht j (by simp [hj])
    have h₀ := ih ht' r y ψ hψ hy
    have hmask := weight_addMask (fun i => face g.op.mask (v i)) y
    have hfour := fault_flips_at_most_four v g.op
    have h₁ := ih ht' (r+1) _ _ (supported_permute v y ψ hψ g.op) (by omega)
    rw [(permute g.op).norm_map ψ] at h₁
    let a : ℂ := Real.cos g.angle
    let d : ℂ := Complex.I * (Real.sin g.angle : ℂ)
    let F := (failProject v root).comp (circuit gs)
    have ha : ‖a‖ ≤ 1 := by simpa only [a, Complex.norm_real,Real.norm_eq_abs] using Real.abs_cos_le_one g.angle
    have hd : ‖d‖ ≤ δ^8 := by
      simpa only [d, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, one_mul] using Real.abs_sin_le_abs.trans (ht g (by simp))
    have hcos := mul_le_mul_of_nonneg_right ha (norm_nonneg (F ψ))
    have hsin := mul_le_mul_of_nonneg_right hd (norm_nonneg (F (permute g.op ψ)))
    change δ ^ (8*r) * ‖F (a • ψ + d • (permute g.op ψ))‖ ≤ _
    rw [map_add, map_smul, map_smul]
    have ht₂ := norm_add_le (a • F ψ) (d • F (permute g.op ψ))
    rw [norm_smul, norm_smul] at ht₂
    have hstep := mul_le_mul_of_nonneg_left
      (ht₂.trans (add_le_add hcos hsin)) (pow_nonneg hδ (8*r))
    simp only [one_mul, mul_add, ←mul_assoc, ←pow_add] at hstep
    change δ ^ (8*r) * ‖F ψ‖ ≤ _ at h₀
    change δ ^ (8*(r+1)) * ‖F (permute g.op ψ)‖ ≤ _ at h₁
    rw [Nat.mul_add, Nat.mul_one] at h₁
    refine hstep.trans ((add_le_add h₀ h₁).trans ?_)
    simp only [List.length_cons,pow_succ]
    linarith

/-- Per-block coherent Born probability, directly for a list of physical
one-edge Z and two-edge ZZ rotations. -/
theorem block_failure_bound {L : ℕ} [NeZero L] {B : Type*} [Fintype B]
    (v : B ↪ Site L) (root : B) (δ : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (gs : List (Gate L)) (ht : ∀ g ∈ gs, |g.angle| ≤ δ ^ 8)
    (ψ : State L) (hψ : supported v (fun _ => false) ψ) (hn : ‖ψ‖ = 1) :
    ‖failProject v root (circuit gs ψ)‖^2 ≤ (2^gs.length * δ^Fintype.card B)^2 := by
  have h := weighted_circuit_bound v root δ hδ hδ₁ gs ht 0 (fun _ => false) ψ hψ
    (by simp [weight])
  simp [hn] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem cut_state_supported {L : ℕ} [NeZero L] {B : Type*} (v : B ↪ Site L)
    (ψ : State L) (hc : ∀ x, ψ x ≠ 0 → ∃ a, x = cut a) :
    supported v (fun _ => false) ψ := by
  intro x hx
  obtain ⟨a,rfl⟩ := hc x hx
  funext i
  exact face_cut a (v i)

/-- The factor two disappears on the squared norm after reindexing the
two terms by the involutive Pauli shift. -/
private theorem rotate_pair (t : ℝ) (a b : ℂ) :
    ‖(Real.cos t : ℂ)*a + Complex.I*(Real.sin t : ℂ)*b‖^2 +
    ‖(Real.cos t : ℂ)*b + Complex.I*(Real.sin t : ℂ)*a‖^2 =
    ‖a‖^2 + ‖b‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  nlinarith only [Real.sin_sq_add_cos_sq t,
    congrArg (fun x : ℝ => x*(a.re^2 + a.im^2 + b.re^2 + b.im^2))
      (Real.sin_sq_add_cos_sq t)]

theorem rotate_norm {L : ℕ} [NeZero L] (g : Gate L) (ψ : State L) :
    ‖rotate g ψ‖ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  let e := toggle g.op
  let f := fun x : Word L => ‖(rotate g ψ) x‖^2
  let h := fun x : Word L => ‖ψ x‖^2
  have hp (x : Word L) : f x + f (e x) = h x + h (e x) := by
    have hh : e (e x) = x := e.left_inv x
    change ‖(Real.cos g.angle : ℂ) * ψ x + Complex.I * (Real.sin g.angle : ℂ) * ψ (e x)‖^2 +
      ‖(Real.cos g.angle : ℂ) * ψ (e x) + Complex.I * (Real.sin g.angle : ℂ) * ψ (e (e x))‖^2 = _
    rw [hh]
    exact rotate_pair _ _ _
  have hs : ∑ x, (f x + f (e x)) = ∑ x, (h x + h (e x)) := Finset.sum_congr rfl (fun x _ => hp x)
  simp only [Finset.sum_add_distrib, e.sum_comp] at hs
  change ∑ x, f x = ∑ x, h x
  linarith

private theorem rotate_comm {L : ℕ} [NeZero L] (f g : Gate L) (ψ : State L) :
    rotate f (rotate g ψ) = rotate g (rotate f ψ) := by
  ext x
  have h : addMask g.op.mask (addMask f.op.mask x) =
      addMask f.op.mask (addMask g.op.mask x) := by
    funext i; simp only [addMask, Bool.xor_left_comm]
  change (Real.cos f.angle : ℂ) * (_ * _ + _ * _) + _ * (_ * _ + _ * _) =
    (Real.cos g.angle : ℂ) * (_ * _ + _ * _) + _ * (_ * _ + _ * _)
  exact (show
    (Real.cos f.angle : ℂ) * ((Real.cos g.angle : ℂ)*ψ x + Complex.I*(Real.sin g.angle : ℂ)*ψ (addMask g.op.mask x)) +
    Complex.I*(Real.sin f.angle : ℂ) * ((Real.cos g.angle : ℂ)*ψ (addMask f.op.mask x) +
    Complex.I*(Real.sin g.angle : ℂ)*ψ (addMask g.op.mask (addMask f.op.mask x))) =
    (Real.cos g.angle : ℂ) * ((Real.cos f.angle : ℂ)*ψ x + Complex.I*(Real.sin f.angle : ℂ)*ψ (addMask f.op.mask x)) +
    Complex.I*(Real.sin g.angle : ℂ) * ((Real.cos f.angle : ℂ)*ψ (addMask g.op.mask x) +
    Complex.I*(Real.sin f.angle : ℂ)*ψ (addMask f.op.mask (addMask g.op.mask x))) by rw [h]; ring)


theorem circuit_rotate_comm {L : ℕ} [NeZero L] (gs : List (Gate L))
    (g : Gate L) (ψ : State L) : circuit gs (rotate g ψ) = rotate g (circuit gs ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons f fs ih =>
    change circuit fs (rotate f (rotate g ψ)) = rotate g (circuit fs (rotate f ψ))
    rw [rotate_comm f g, ih]

def active {L : ℕ} {B : Type*} [Fintype B] (v : B ↪ Site L) (g : Gate L) : Bool :=
  decide (∃ i, face g.op.mask (v i) = true)

private theorem read_inactive {L : ℕ} {B : Type*} [Fintype B] (v : B ↪ Site L)
    (g : Gate L) (hg : active v g = false) (x : Word L) :
    (fun i => face (addMask g.op.mask x) (v i)) = (fun i => face x (v i)) := by
  simp only [active,decide_eq_false_iff_not,not_exists] at hg
  funext i
  have h : face g.op.mask (v i) = false := Bool.eq_false_iff.mpr (hg i)
  simp [face_add,h]

private theorem project_inactive {L : ℕ} [NeZero L] {B : Type*} [Fintype B] (v : B ↪ Site L)
    (root : B) (g : Gate L) (hg : active v g = false) (ψ : State L) :
    failProject v root (rotate g ψ) = rotate g (failProject v root ψ) := by
  ext x
  let y := fun i => face x (v i)
  let z := fun i => face (addMask g.op.mask x) (v i)
  change (if decode (syndrome root y) ≠ y then
    (Real.cos g.angle : ℂ) * ψ x + Complex.I * (Real.sin g.angle : ℂ) * ψ (addMask g.op.mask x) else 0) =
    (Real.cos g.angle : ℂ) * (if decode (syndrome root y) ≠ y then ψ x else 0) +
    (Complex.I * (Real.sin g.angle : ℂ)) * (if decode (syndrome root z) ≠ z then ψ (addMask g.op.mask x) else 0)
  have hz : z = y := read_inactive v g hg x
  rw [hz]
  split <;> simp

/-- Gates invisible to every measured face can be discarded even in the
presence of coherent interference. -/
theorem discard_inactive {L : ℕ} [NeZero L] {B : Type*} [Fintype B] (v : B ↪ Site L)
    (root : B) (gs : List (Gate L)) (ψ : State L) :
    ‖failProject v root (circuit gs ψ)‖ = ‖failProject v root (circuit (gs.filter (active v)) ψ)‖ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    cases h : active v g with
    | true =>
      simp only [List.filter_cons, h, if_true, Bool.true_eq]
      exact ih (rotate g ψ)
    | false =>
      simp only [List.filter_cons, h, Bool.false_eq_true, if_false]
      change ‖failProject v root (circuit gs (rotate g ψ))‖ = _
      rw [circuit_rotate_comm, project_inactive v root g h, rotate_norm, ih]

/-- An explicit constant angle threshold for a circuit with at most c b
active rotations on this block. Entries of the list may include any
number of rotations disjoint from the block. -/
theorem local_decoding_threshold {L : ℕ} [NeZero L] {B : Type*} [Fintype B]
    (v : B ↪ Site L) (root : B) (c : ℕ) (gs : List (Gate L))
    (hm : (gs.filter (active v)).length ≤ c * Fintype.card B)
    (ht : ∀ g ∈ gs, |g.angle| ≤ ((1/2 : ℝ)^(c+1))^8)
    (ψ : State L) (hψ : supported v (fun _ => false) ψ) (hn : ‖ψ‖ = 1) :
    ‖failProject v root (circuit gs ψ)‖^2 ≤ (1/2 : ℝ)^Fintype.card B := by
  rw [discard_inactive]
  have hd : 0 ≤ (1/2 : ℝ)^(c+1) := by positivity
  have hd₁ : (1/2 : ℝ)^(c+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  apply (block_failure_bound v root _ hd hd₁ _ (fun g hg => ht g (List.mem_filter.mp hg).1) ψ hψ hn).trans
  have hm' : (2 : ℝ) ^ (gs.filter (active v)).length ≤ 2 ^ (c * Fintype.card B) :=
    pow_le_pow_right₀ (by norm_num) hm
  have hconst : (2 : ℝ)^c * (1/2 : ℝ)^(c+1) = 1/2 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  have hprod := mul_le_mul_of_nonneg_right hm' (pow_nonneg hd (Fintype.card B))
  rw [pow_mul, ←mul_pow, hconst] at hprod
  refine (pow_le_pow_left₀ (by positivity) hprod 2).trans ?_
  have ht' : (1/2 : ℝ)^Fintype.card B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) (Fintype.card B))
    (sub_nonneg.mpr ht')]


/-- Four vertices on a face, and four edges incident to a vertex. -/
def corner {L : ℕ} (f : Site L) (i : Fin 4) : Site L :=
  ![f, f + dx L, f + dy L, f + dx L + dy L] i

def spoke {L : ℕ} (u : Site L) (i : Fin 4) : Edge L :=
  ![(true,u), (false,u), (true,u - dx L), (false,u - dy L)] i

private theorem either_on (a b : Bool) (h : (a ^^ b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp_all

theorem spoke_on_corner {L : ℕ} (u f : Site L) (j : Fin 4)
    (h : face (single (spoke u j)) f = true) : ∃ i, corner f i = u := by
  fin_cases j
  · change face (single (true,u)) f = true at h
    rw [single_face] at h
    rcases either_on _ _ h with h | h
    · exact ⟨0,of_decide_eq_true h⟩
    · exact ⟨2,eq_sub_iff_add_eq.mp (of_decide_eq_true h)⟩
  · change face (single (false,u)) f = true at h
    rw [single_face] at h
    rcases either_on _ _ h with h | h
    · exact ⟨0,of_decide_eq_true h⟩
    · exact ⟨1,eq_sub_iff_add_eq.mp (of_decide_eq_true h)⟩
  · change face (single (true,u - dx L)) f = true at h
    rw [single_face] at h
    rcases either_on _ _ h with h | h
    · exact ⟨1,eq_sub_iff_add_eq.mp (of_decide_eq_true h)⟩
    · have hh := eq_sub_iff_add_eq.mp (eq_sub_iff_add_eq.mp (of_decide_eq_true h))
      exact ⟨3, by simpa [corner,add_comm,add_left_comm,add_assoc] using hh⟩
  · change face (single (false,u - dy L)) f = true at h
    rw [single_face] at h
    rcases either_on _ _ h with h | h
    · exact ⟨2,eq_sub_iff_add_eq.mp (of_decide_eq_true h)⟩
    · exact ⟨3,eq_sub_iff_add_eq.mp (eq_sub_iff_add_eq.mp (of_decide_eq_true h))⟩

/-- Two single-edge rotations per vertex, and all six unordered pairs of its four
incident edges. Every slot may have its own real angle. -/
def slotFault {L : ℕ} (u : Site L) (j : Fin 8) : Fault L :=
  let one := fun i => Fault.singleZ (spoke u i)
  let two := fun i j => Fault.doubleZ (spoke u i) (spoke u j)
  ![one 0, one 1, two 0 1, two 0 2, two 0 3, two 1 2, two 1 3, two 2 3] j

private theorem double_on_corner {L : ℕ} (u f : Site L) (i j : Fin 4)
    (h : face (Fault.doubleZ (spoke u i) (spoke u j)).mask f = true) :
    ∃ k, corner f k = u := by
  rw [Fault.mask,face_add] at h
  rcases either_on _ _ h with h | h
  · exact spoke_on_corner _ _ i h
  · exact spoke_on_corner _ _ j h

theorem slot_on_corner {L : ℕ} (u f : Site L) (j : Fin 8)
    (h : face (slotFault u j).mask f = true) : ∃ i, corner f i = u := by
  fin_cases j
  · exact spoke_on_corner _ _ 0 h
  · exact spoke_on_corner _ _ 1 h
  · exact double_on_corner _ _ 0 1 h
  · exact double_on_corner _ _ 0 2 h
  · exact double_on_corner _ _ 0 3 h
  · exact double_on_corner _ _ 1 2 h
  · exact double_on_corner _ _ 1 3 h
  · exact double_on_corner _ _ 2 3 h

abbrev SlotKind := Fin 8 ⊕ Bool
abbrev Slot (L : ℕ) := Site L × SlotKind

/-- The two additional interactions on each elementary square join its opposite edges. -/
def allFault {L : ℕ} (u : Site L) : SlotKind → Fault L
  | .inl j => slotFault u j
  | .inr dir => .doubleZ (dir,u) (dir,u + (if dir then dy L else dx L))

def nearSite {L : ℕ} (f : Site L) (j : Fin 6) : Site L :=
  ![f,f + dx L,f + dy L,f + dx L + dy L,f - dx L,f - dy L] j

theorem active_near_site {L : ℕ} (u f : Site L) (j : SlotKind)
    (h : face (allFault u j).mask f = true) : ∃ i, nearSite f i = u := by
  cases j with
  | inl j =>
    obtain ⟨i,hi⟩ := slot_on_corner u f j h
    fin_cases i
    · exact ⟨0,hi⟩
    · exact ⟨1,hi⟩
    · exact ⟨2,hi⟩
    · exact ⟨3,hi⟩
  | inr dir =>
    cases dir with
    | false =>
      change face (addMask (single (false,u)) (single (false,u + dx L))) f = true at h
      rw [face_add,single_face,single_face] at h
      rcases either_on _ _ h with h | h <;> rcases either_on _ _ h with h | h
      · exact ⟨0,of_decide_eq_true h⟩
      · exact ⟨1,eq_sub_iff_add_eq.mp (of_decide_eq_true h)⟩
      · exact ⟨4,sub_eq_iff_eq_add.mpr (of_decide_eq_true h)⟩
      · exact ⟨0,by simpa [nearSite] using of_decide_eq_true h⟩
    | true =>
      change face (addMask (single (true,u)) (single (true,u + dy L))) f = true at h
      rw [face_add,single_face,single_face] at h
      rcases either_on _ _ h with h | h <;> rcases either_on _ _ h with h | h
      · exact ⟨0,of_decide_eq_true h⟩
      · exact ⟨2,eq_sub_iff_add_eq.mp (of_decide_eq_true h)⟩
      · exact ⟨5,sub_eq_iff_eq_add.mpr (of_decide_eq_true h)⟩
      · exact ⟨0,by simpa [nearSite] using of_decide_eq_true h⟩

def slotGate {L : ℕ} (t : Slot L → ℝ) (s : Slot L) : Gate L :=
  ⟨allFault s.1 s.2, t s⟩

def sitesOf {L : ℕ} {B : Type*} [Fintype B] (v : B ↪ Site L) : Finset (Site L) :=
  Finset.univ.image (fun p : B × Fin 6 => nearSite (v p.1) p.2)

theorem count_active_slots {L : ℕ} [NeZero L] {B : Type*} [Fintype B]
    (v : B ↪ Site L) (slots : List (Slot L)) (hslots : slots.Nodup) (t : Slot L → ℝ) :
    (((slots.map (slotGate t)).filter (active v)).length) ≤ 60 * Fintype.card B := by
  classical
  let use := fun s : Slot L => active v (slotGate t s)
  have heq : ((slots.map (slotGate t)).filter (active v)).length = (slots.filter use).length := by
    induction slots with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.filter_cons]
      have hi := ih (List.nodup_cons.mp hslots).2
      cases h : active v (slotGate t a) <;> simp_all [use]
  rw [heq, ←List.toFinset_card_of_nodup (hslots.filter _)]
  have hsub : (slots.filter use).toFinset ⊆ (sitesOf v) ×ˢ (Finset.univ : Finset SlotKind) := by
    intro s hs
    have hu := (List.mem_filter.mp (List.mem_toFinset.mp hs)).2
    obtain ⟨i,hi⟩ := of_decide_eq_true (show decide (∃ i, face (allFault s.1 s.2).mask (v i) = true) = true from hu)
    obtain ⟨j,hj⟩ := active_near_site s.1 (v i) s.2 hi
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, hj⟩, Finset.mem_univ _⟩
  have hc : (sitesOf v).card ≤ Fintype.card B * 6 := by
    simpa [sitesOf,Fintype.card_prod] using
      (Finset.card_image_le (s := Finset.univ) (f := fun p : B × Fin 6 => nearSite (v p.1) p.2))
  have hs := Finset.card_le_card hsub
  simp only [Finset.card_product, Finset.card_univ, SlotKind, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin] at hs
  omega

/-- Small-angle threshold for the explicit square-torus circuit, including
all vertex-sharing and face-opposite edge pairs. No local gate-count assumption. -/
theorem square_torus_threshold {L : ℕ} [NeZero L] {B : Type*} [Fintype B]
    (v : B ↪ Site L) (root : B) (slots : List (Slot L)) (hslots : slots.Nodup)
    (t : Slot L → ℝ) (ht : ∀ s ∈ slots, |t s| ≤ ((1/2 : ℝ)^61)^8)
    (ψ : State L) (hψ : supported v (fun _ => false) ψ) (hn : ‖ψ‖ = 1) :
    ‖failProject v root (circuit (slots.map (slotGate t)) ψ)‖^2 ≤ (1/2 : ℝ)^Fintype.card B := by
  apply local_decoding_threshold v root 60 _ (count_active_slots v slots hslots t) _ ψ hψ hn
  intro g hg
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hg
  exact ht s hs


def cuts (L : ℕ) [NeZero L] : Finset (Word L) := Finset.univ.image cut

def input (L : ℕ) [NeZero L] : State L :=
  (WithLp.equiv 2 _).symm fun x => if x ∈ cuts L then ((Real.sqrt (cuts L).card)⁻¹ : ℝ) else 0

theorem input_supported {L : ℕ} [NeZero L] {B : Type*} (v : B ↪ Site L) :
    supported v (fun _ => false) (input L) := by
  apply cut_state_supported
  intro x hx
  by_cases hm : x ∈ cuts L
  · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hm
    exact ⟨a,ha.symm⟩
  · exact False.elim (hx (by simp [input,hm]))

theorem input_normalized (L : ℕ) [NeZero L] : ‖input L‖ = 1 := by
  classical
  have hne : (cuts L).Nonempty := ⟨cut (fun _ => false),
    Finset.mem_image.mpr ⟨_, Finset.mem_univ _,rfl⟩⟩
  have hc : (0 : ℝ) < (cuts L).card := by exact_mod_cast hne.card_pos
  rw [EuclideanSpace.norm_eq]
  have hrs : ∀ x : Word L, ‖input L x‖^2 =
      if x ∈ cuts L then ((cuts L).card : ℝ)⁻¹ else 0 := by
    intro x
    by_cases hx : x ∈ cuts L
    · simp only [input,WithLp.equiv_symm_apply, WithLp.ofLp_toLp, hx,if_true,Complex.norm_real,
        Real.norm_eq_abs,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,
        Real.sq_sqrt hc.le]
    · simp [input,hx]
  simp_rw [hrs]
  simp [← Finset.sum_filter, hc.ne']

open scoped Classical

def failed {L : ℕ} {B : Type*} [Fintype B] (v : B ↪ Site L) (root : B)
    (x : Word L) : Prop := decode (syndrome root (fun i => face x (v i))) ≠ (fun i => face x (v i))

theorem failure_mass {L : ℕ} [NeZero L] {B : Type*} [Fintype B] (v : B ↪ Site L)
    (root : B) (ψ : State L) :
    (∑ x, if failed v root x then ‖ψ x‖^2 else 0) = ‖failProject v root ψ‖^2 := by
  classical
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : failed v root x
  · rw [if_pos h]; unfold failed at h; simp [failProject, h]
  · rw [if_neg h]; unfold failed at h; simp [failProject, not_not.mp h]

/-- Full union bound for retained blocks of possibly different sizes, from a
normalized physical X-basis cut superposition and the original list of slots. -/
theorem square_torus_any_failure {L : ℕ} [NeZero L] {I : Type*} [Fintype I]
    (B : I → Type*) [∀ i, Fintype (B i)] (v : ∀ i, B i ↪ Site L) (root : ∀ i, B i)
    (b : ℕ) (hb : ∀ i, b ≤ Fintype.card (B i)) (slots : List (Slot L)) (hslots : slots.Nodup)
    (t : Slot L → ℝ) (ht : ∀ s ∈ slots, |t s| ≤ ((1/2 : ℝ)^61)^8) :
    (∑ x : Word L, if ∃ i, failed (v i) (root i) x then
      ‖circuit (slots.map (slotGate t)) (input L) x‖^2 else 0) ≤
      Fintype.card I * (1/2 : ℝ)^b := by
  classical
  let ψ := circuit (slots.map (slotGate t)) (input L)
  let law := fun x : Word L => ‖ψ x‖^2
  change FiniteProbability.eventMass law (fun x => ∃ i, failed (v i) (root i) x) ≤ _
  refine (FiniteProbability.union_bound law (fun x => sq_nonneg _)
    (fun x => ∃ i, failed (v i) (root i) x) (fun i => failed (v i) (root i)) (fun _ h => h)).trans ?_
  calc
    _ ≤ ∑ _i : I, (1/2 : ℝ)^b := by
      apply Finset.sum_le_sum
      intro i _
      change (∑ x, if failed (v i) (root i) x then ‖ψ x‖^2 else 0) ≤ _
      rw [failure_mass]
      exact (square_torus_threshold (v i) (root i) slots hslots t ht _ (input_supported _) (input_normalized L)).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hb i))
    _ = _ := by simp

/-- b ≥ (a+1) log₂ n turns the global bound into n⁻ᵃ. -/
theorem logarithmic_block_bound (n b : ℕ) (hn : 0 < n) (a : ℝ)
    (hb : (a+1) * Real.logb 2 n ≤ b) :
    n * (1/2 : ℝ)^b ≤ (n : ℝ)^(-a) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (n : ℝ)^(a+1) ≤ (2 : ℝ)^b := by
    rw [← Real.rpow_natCast]
    apply (Real.logb_le_iff_le_rpow (by norm_num) (Real.rpow_pos_of_pos hn' _)).mp
    simpa only [Real.logb_rpow_eq_mul_logb_of_pos hn'] using hb
  have hh : (1/2 : ℝ)^b = ((2 : ℝ)^b)⁻¹ := by simp
  rw [hh]
  calc
    _ ≤ (n : ℝ) * ((n : ℝ)^(a+1))⁻¹ := by
      gcongr
    _ = _ := by
      rw [←Real.rpow_neg hn'.le, show -(a+1) = (-a)-1 by ring,
        Real.rpow_sub hn', Real.rpow_one]
      field_simp

/-- The exact diagonal phase on each two-qubit basis state. Multiplying the
four factors produces the original controlled phase including its global factor. -/
theorem controlled_phase_decomposition (t : ℝ) (a b : Bool) :
    let c := Complex.I * (t : ℂ) / 4
    let z := fun bit : Bool => if bit then (-1 : ℂ) else 1
    Complex.exp c * Complex.exp (-c * z a) * Complex.exp (-c * z b) *
      Complex.exp (c * z a * z b) =
      if a && b then Complex.exp (Complex.I * (t : ℂ)) else 1 := by
  dsimp only
  repeat rw [←Complex.exp_add]
  cases a <;> cases b <;> simp <;> ring_nf

end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.OffPeak
section

open scoped BigOperators

namespace PeakedCircuits.OffPeak

noncomputable section

/-- One joint-probability row for a syndrome, indexed by the block failure bit. -/
structure Row where
  pass : ℝ
  fail : ℝ
  pass_nonneg : 0 ≤ pass
  fail_nonneg : 0 ≤ fail

def Row.mass (p : Row) : ℝ := p.pass + p.fail

def Row.condFail (p : Row) : ℝ := p.fail / p.mass

theorem Row.mass_nonneg (p : Row) : 0 ≤ p.mass :=
  add_nonneg p.pass_nonneg p.fail_nonneg

def determinant (p q : Row) : ℝ := p.fail * q.pass - p.pass * q.fail

def sign (a : ℝ) : ℝ := if a > 0 then 1 else if a < 0 then -1 else 0

theorem sign_mul (a : ℝ) : sign a * a = |a| := by
  rcases lt_trichotomy a 0 with hn | hz | hp
  · simp [sign, not_lt_of_ge (le_of_lt hn), hn, abs_of_neg hn]
  · simp [sign, hz]
  · simp [sign, hp, abs_of_pos hp]

theorem abs_sign_le_one (a : ℝ) : |sign a| ≤ 1 := by
  rcases lt_trichotomy a 0 with hn | hz | hp
  · simp [sign, not_lt_of_ge (le_of_lt hn), hn]
  · simp [sign, hz]
  · simp [sign, hp]

/-- The conditional TVD is the absolute difference of the Bernoulli parameters. -/
def conditionalTVD (p q : Row) : ℝ := |p.condFail - q.condFail|

theorem conditionalTVD_eq (p q : Row) (hp : 0 < p.mass) (hq : 0 < q.mass) :
    conditionalTVD p q = |determinant p q| / (p.mass * q.mass) := by
  have h : p.condFail - q.condFail = determinant p q / (p.mass * q.mass) := by
    unfold Row.condFail determinant
    field_simp [ne_of_gt hp, ne_of_gt hq]
    unfold Row.mass
    ring
  rw [conditionalTVD, h, abs_div, abs_of_pos (mul_pos hp hq)]

theorem positive_masses (p q : Row) (hd : determinant p q ≠ 0) :
    0 < p.mass ∧ 0 < q.mass := by
  constructor
  · by_contra! hn
    have h₀ : p.pass = 0 := by unfold Row.mass at hn; linarith [p.pass_nonneg, p.fail_nonneg]
    have h₁ : p.fail = 0 := by unfold Row.mass at hn; linarith [p.pass_nonneg, p.fail_nonneg]
    exact hd (by simp [determinant, h₀, h₁])
  · by_contra! hn
    have h₀ : q.pass = 0 := by unfold Row.mass at hn; linarith [q.pass_nonneg, q.fail_nonneg]
    have h₁ : q.fail = 0 := by unfold Row.mass at hn; linarith [q.pass_nonneg, q.fail_nonneg]
    exact hd (by simp [determinant, h₀, h₁])

/-- Score in Eq. (main-offpeak-score), with the centered term evaluated in each branch. -/
def score (p q : Row) (failure : Bool) : ℝ :=
  sign (determinant p q) * (if failure then p.pass else -p.fail)

theorem abs_score_le_one (p q : Row) (hp : p.mass ≤ 1) (f : Bool) :
    |score p q f| ≤ 1 := by
  have h₀ : p.pass ≤ 1 := by unfold Row.mass at hp; linarith [p.fail_nonneg]
  have h₁ : p.fail ≤ 1 := by unfold Row.mass at hp; linarith [p.pass_nonneg]
  cases f
  · simpa [score, abs_mul, abs_of_nonneg p.fail_nonneg] using
      (mul_le_one₀ (abs_sign_le_one (determinant p q)) p.fail_nonneg h₁)
  · simpa [score, abs_mul, abs_of_nonneg p.pass_nonneg] using
      (mul_le_one₀ (abs_sign_le_one (determinant p q)) p.pass_nonneg h₀)

def rowMean (p q r : Row) : ℝ :=
  (r.pass * score p q false + r.fail * score p q true) / r.mass

theorem honest_row_mean (p q : Row) : rowMean p q p = 0 := by
  unfold rowMean score
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h : p.pass * (sign (determinant p q) * -p.fail) +
      p.fail * (sign (determinant p q) * p.pass) = 0 := by ring
  rw [h, zero_div]

theorem pauli_row_mean (p q : Row) : rowMean p q q = -|determinant p q| / q.mass := by
  unfold rowMean score
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1
  rw [← sign_mul (determinant p q)]
  unfold determinant
  ring

theorem conditional_gap (p q : Row) (g : ℝ) (hg : 0 < g)
    (hdet : g ≤ |determinant p q|) (hq : q.mass ≤ 1) :
    rowMean p q q ≤ -g := by
  have hne : determinant p q ≠ 0 := by
    intro he
    rw [he, abs_zero] at hdet
    linarith
  rw [pauli_row_mean, div_le_iff₀ (positive_masses p q hne).2]
  have h := mul_le_mul_of_nonneg_left hq hg.le
  linarith

/-- A syndrome marginal can change arbitrarily if the Pauli conditional is preserved. -/
theorem marginal_robust_gap {S : Type*} [Fintype S] (p q : S → Row) (r : S → ℝ)
    (hr : ∀ s, 0 ≤ r s) (hnorm : ∑ s, r s = 1) (g : ℝ) (hg : 0 < g)
    (hdet : ∀ s, g ≤ |determinant (p s) (q s)|) (hq : ∀ s, (q s).mass ≤ 1) :
    (∑ s, r s * rowMean (p s) (q s) (q s)) ≤ -g := by
  calc
    (∑ s, r s * rowMean (p s) (q s) (q s)) ≤ ∑ s, r s * (-g) := by
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left (conditional_gap (p s) (q s) g hg (hdet s) (hq s)) (hr s)
    _ = -g := by rw [← Finset.sum_mul, hnorm, one_mul]

theorem honest_marginal_mean {S : Type*} [Fintype S] (p q : S → Row) (r : S → ℝ) :
    (∑ s, r s * rowMean (p s) (q s) (p s)) = 0 := by simp [honest_row_mean]

private theorem product_error (a b c d η : ℝ) (ha : |a| ≤ 1) (hd : |d| ≤ 1)
    (h₁ : |a - b| ≤ η) (h₂ : |c - d| ≤ η) : |a * c - b * d| ≤ 2 * η := by
  have hη : 0 ≤ η := (abs_nonneg _).trans h₁
  have hsplit : a * c - b * d = a * (c - d) + (a - b) * d := by ring
  rw [hsplit]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have h₃ : |a| * |c - d| ≤ η := by
    exact (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)).trans (by
      simpa using mul_le_mul_of_nonneg_right ha hη)
  have h₄ : |a - b| * |d| ≤ η := by
    exact (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans (by
      simpa using mul_le_mul_of_nonneg_left hd hη)
  linarith

private theorem row_entry_bounds (p : Row) (hp : p.mass ≤ 1) :
    |p.pass| ≤ 1 ∧ |p.fail| ≤ 1 := by
  unfold Row.mass at hp
  rw [abs_of_nonneg p.pass_nonneg, abs_of_nonneg p.fail_nonneg]
  constructor <;> linarith [p.pass_nonneg, p.fail_nonneg]

/-- Absolute entrywise calibration errors preserve the determinant sign and
change each score by at most the calibration error. Approximate entries can
be clipped to [0,1] before use. -/
theorem calibration_stable (p q p' q' : Row) (η : ℝ)
    (hp : p.mass ≤ 1) (hq'₀ : |q'.pass| ≤ 1) (hq'₁ : |q'.fail| ≤ 1)
    (hp₀ : |p.pass - p'.pass| ≤ η) (hp₁ : |p.fail - p'.fail| ≤ η)
    (hq₀ : |q.pass - q'.pass| ≤ η) (hq₁ : |q.fail - q'.fail| ≤ η)
    (hgap : 4 * η < |determinant p q|) :
    sign (determinant p' q') = sign (determinant p q) ∧
      ∀ f : Bool, |score p q f - score p' q' f| ≤ η := by
  have hpabs := row_entry_bounds p hp
  have hη : 0 ≤ η := (abs_nonneg _).trans hp₀
  have hdet : |determinant p q - determinant p' q'| ≤ 4 * η := by
    have h₁ := product_error p.fail p'.fail q.pass q'.pass η hpabs.2 hq'₀ hp₁ hq₀
    have h₂ := product_error p.pass p'.pass q.fail q'.fail η hpabs.1 hq'₁ hp₀ hq₁
    unfold determinant
    have h : p.fail * q.pass - p.pass * q.fail - (p'.fail * q'.pass - p'.pass * q'.fail) =
        (p.fail * q.pass - p'.fail * q'.pass) - (p.pass * q.fail - p'.pass * q'.fail) := by ring
    rw [h]
    exact (abs_sub _ _).trans (by linarith)
  have hsign : sign (determinant p' q') = sign (determinant p q) := by
    have h₁ := (abs_le.mp hdet).1
    have h₂ := (abs_le.mp hdet).2
    rcases lt_trichotomy (determinant p q) 0 with hn | hz | hh
    · rw [abs_of_neg hn] at hgap
      have hh' : determinant p' q' < 0 := by linarith
      simp [sign, hn, hh', not_lt_of_ge hn.le, not_lt_of_ge hh'.le]
    · rw [hz, abs_zero] at hgap
      linarith
    · rw [abs_of_pos hh] at hgap
      have hh' : 0 < determinant p' q' := by linarith
      simp [sign, hh, hh']
  refine ⟨hsign, fun f => ?_⟩
  unfold score
  rw [hsign, ← mul_sub, abs_mul]
  calc
    _ ≤ 1 * η := by
      apply mul_le_mul (abs_sign_le_one _) _ (abs_nonneg _) (by norm_num)
      cases f
      · change |-p.fail - -p'.fail| ≤ η
        rwa [neg_sub_neg, abs_sub_comm]
      · simpa using hp₀
    _ = _ := one_mul _

/-- If the Pauli syndrome marginal dominates the coherent one up to a factor,
the averaged conditional TVD is controlled by the two failure rates. -/
theorem average_conditionalTVD_bound {S : Type*} [Fintype S] (p q : S → Row) (C : ℝ)
    (hC : 0 ≤ C) (hdom : ∀ s, (p s).mass ≤ C * (q s).mass) :
    (∑ s, (p s).mass * conditionalTVD (p s) (q s)) ≤
      (∑ s, (p s).fail) + C * (∑ s, (q s).fail) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  rcases eq_or_lt_of_le (p s).mass_nonneg with hp | hp
  · have hz : (p s).fail = 0 := by
      have hn := (p s).pass_nonneg
      unfold Row.mass at hp
      linarith [(p s).fail_nonneg]
    simpa [← hp, hz] using mul_nonneg hC (q s).fail_nonneg
  · have hq : 0 < (q s).mass := by
      rcases eq_or_lt_of_le (q s).mass_nonneg with hz | hh
      · have h := hdom s
        rw [← hz, mul_zero] at h
        linarith
      · exact hh
    have hpf : 0 ≤ (p s).condFail := div_nonneg (p s).fail_nonneg hp.le
    have hqf : 0 ≤ (q s).condFail := div_nonneg (q s).fail_nonneg hq.le
    have hp' : (p s).mass * (p s).condFail = (p s).fail := by
      unfold Row.condFail
      field_simp [hp.ne']
    have hq' : (q s).mass * (q s).condFail = (q s).fail := by
      unfold Row.condFail
      field_simp [hq.ne']
    calc
      _ ≤ (p s).mass * ((p s).condFail + (q s).condFail) := by
        apply mul_le_mul_of_nonneg_left _ hp.le
        unfold conditionalTVD
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg hpf, abs_of_nonneg hqf])
      _ = (p s).fail + (p s).mass * (q s).condFail := by rw [mul_add, hp']
      _ ≤ _ := by
        apply add_le_add_right
        rw [← hq', ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hdom s) hqf

/-- The witness of Appendix G: the two masses are split 3:1 and 1:1, respectively. -/
theorem witness_determinant (p q : Row) (m : ℝ)
    (h₀ : p.pass = 3 * m / 4) (h₁ : p.fail = m / 4)
    (hq₀ : q.pass = m / 2) (hq₁ : q.fail = m / 2) :
    |determinant p q| = m ^ 2 / 4 := by
  rw [determinant, h₀, h₁, hq₀, hq₁]
  have he : m / 4 * (m / 2) - 3 * m / 4 * (m / 2) = -(m ^ 2 / 4) := by ring
  rw [he, abs_neg, abs_of_nonneg (by positivity)]

/-- Reversing the decoder's labelling changes only the sign of the determinant. -/
theorem swap_determinant (p q : Row) :
    determinant ⟨p.fail, p.pass, p.fail_nonneg, p.pass_nonneg⟩
      ⟨q.fail, q.pass, q.fail_nonneg, q.pass_nonneg⟩ = -determinant p q := by
  unfold determinant
  ring

/-- Turning a uniform pointwise determinant gap into a lower bound on the TVD. -/
theorem conditionalTVD_ge_determinant (p q : Row) (hp : 0 < p.mass) (hq : 0 < q.mass)
    (hp₁ : p.mass ≤ 1) (hq₁ : q.mass ≤ 1) :
    |determinant p q| ≤ conditionalTVD p q := by
  rw [conditionalTVD_eq p q hp hq, le_div_iff₀ (mul_pos hp hq)]
  have hmul : p.mass * q.mass ≤ 1 := mul_le_one₀ hp₁ hq.le hq₁
  simpa using mul_le_mul_of_nonneg_left hmul (abs_nonneg (determinant p q))

/-- Finite Markov inequality, used for conditioning on typical syndromes. -/
theorem finite_markov {S : Type*} (ss : Finset S) (r v : S → ℝ)
    (hr : ∀ s ∈ ss, 0 ≤ r s) (hv : ∀ s ∈ ss, 0 ≤ v s) (u : ℝ) (hu : 0 < u) :
    (∑ s ∈ ss with u < v s, r s) ≤ (∑ s ∈ ss, r s * v s) / u := by
  classical
  rw [le_div_iff₀ hu, Finset.sum_mul]
  calc
    (∑ s ∈ ss with u < v s, r s * u) ≤ ∑ s ∈ ss with u < v s, r s * v s := by
      apply Finset.sum_le_sum
      intro s hs
      have hs' := Finset.mem_filter.mp hs
      exact mul_le_mul_of_nonneg_left (le_of_lt hs'.2) (hr s hs'.1)
    _ ≤ ∑ s ∈ ss, r s * v s := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun s hs _ => mul_nonneg (hr s hs) (hv s hs))

end

end PeakedCircuits.OffPeak
end

-- Source module: PeakedCircuits.TorusWitness
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! Appendix G. A rooted dual tree provides distinct face-readout words.
Two quarter-angle rotations on opposite pairs of edges through a vertex give
different physical coherent and Pauli laws on the cut-invariant subspace. -/
noncomputable section
namespace PeakedCircuits.Torus
open PeakedCircuits.Decoding
open scoped Classical

def horizontal {L : ℕ} (u : Site L) : Fault L := .doubleZ (spoke u 0) (spoke u 2)
def vertical {L : ℕ} (u : Site L) : Fault L := .doubleZ (spoke u 1) (spoke u 3)

theorem opposite_pairs_form_cut {L : ℕ} (u : Site L) :
    addMask (horizontal u).mask (vertical u).mask = cut (fun v => decide (v = u)) := by
  funext d
  obtain ⟨dir,v⟩ := d
  cases dir <;> simp [horizontal,vertical,spoke,Fault.mask,addMask,single,cut,eq_sub_iff_add_eq]

def CutInvariant {L : ℕ} [NeZero L] (ψ : State L) : Prop :=
  ∀ (a : Site L → Bool) x, ψ (addMask (cut a) x) = ψ x

theorem cut_add {L : ℕ} (a b : Site L → Bool) :
    cut (addMask a b) = addMask (cut a) (cut b) := by
  funext e
  obtain ⟨dir,v⟩ := e
  simp only [cut,addMask,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem input_cut_invariant {L : ℕ} [NeZero L] : CutInvariant (input L) := by
  intro a x
  have hi (a : Site L → Bool) (w : Word L) (hw : w ∈ cuts L) : addMask (cut a) w ∈ cuts L := by
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image.mpr ⟨addMask a b,Finset.mem_univ _,cut_add a b⟩
  have he : addMask (cut a) x ∈ cuts L ↔ x ∈ cuts L := by
    refine ⟨fun h => ?_,hi a x⟩
    have hh := hi a _ h
    have hc : addMask (cut a) (addMask (cut a) x) = x := by funext i; simp [addMask]
    rwa [hc] at hh
  simp [input,he]

theorem invariant_rotations {L : ℕ} [NeZero L] (ψ : State L) (hc : CutInvariant ψ)
    (gs : List (Gate L)) : CutInvariant (circuit gs ψ) := by
  induction gs generalizing ψ with
  | nil => exact hc
  | cons g gs ih =>
    apply ih
    intro a x
    have hm : addMask g.op.mask (addMask (cut a) x) =
        addMask (cut a) (addMask g.op.mask x) := by funext i; simp only [addMask,Bool.xor_left_comm]
    change (Real.cos g.angle : ℂ)*ψ (addMask (cut a) x) + Complex.I*(Real.sin g.angle : ℂ)*
      ψ (addMask g.op.mask (addMask (cut a) x)) = _
    rw [hm,hc,hc]
    rfl

theorem same_on_cut_invariant {L : ℕ} [NeZero L] (ψ : State L) (hc : CutInvariant ψ)
    (u : Site L) (x : Word L) :
    ψ (addMask (horizontal u).mask x) = ψ (addMask (vertical u).mask x) := by
  have h := hc (fun v => decide (v = u)) (addMask (vertical u).mask x)
  rw [←opposite_pairs_form_cut] at h
  have he : addMask (addMask (horizontal u).mask (vertical u).mask) (addMask (vertical u).mask x)
      = addMask (horizontal u).mask x := by
    funext i
    simp [addMask,Bool.xor_assoc]
  rwa [he] at h

def quarter {L : ℕ} (g : Fault L) : Gate L := ⟨g,Real.pi/4⟩

private theorem quarter_amplitudes (a b : ℂ) :
    let c : ℂ := (Real.cos (Real.pi / 4) : ℝ)
    let s : ℂ := Complex.I * (Real.sin (Real.pi / 4) : ℝ)
    c * (c * a + s * b) + s * (c * b + s * a) = Complex.I * b := by
  dsimp only
  rw [Real.cos_pi_div_four,Real.sin_pi_div_four]
  set r : ℂ := ↑(Real.sqrt 2 / 2 : ℝ)
  have hr : r^2 = 1/2 := by
    have hreal : (Real.sqrt 2 / 2 : ℝ)^2 = 1/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    change ((↑(Real.sqrt 2 / 2 : ℝ) : ℂ)^2) = _
    rw [←Complex.ofReal_pow,hreal]
    norm_num
  calc
    _ = (1+Complex.I^2)*r^2*a + (2*r^2)*Complex.I*b := by ring
    _ = _ := by rw [Complex.I_sq,hr]; ring

/-- On the actual physical Hilbert space, the two coherent rotations
implement i times a deterministic Pauli mask, after any preceding list of rotations. -/
theorem coherent_star_witness {L : ℕ} [NeZero L] (u : Site L) (gs : List (Gate L)) :
    let ψ := circuit gs (input L)
    rotate (quarter (horizontal u)) (rotate (quarter (vertical u)) ψ) =
      Complex.I • permute (horizontal u) ψ := by
  dsimp only
  let ψ := circuit gs (input L)
  have hc := invariant_rotations (input L) input_cut_invariant gs
  have hp := same_on_cut_invariant ψ hc u
  ext x
  let h := (horizontal u).mask
  let v := (vertical u).mask
  have hh (z : Word L) : addMask h (addMask h z) = z := by funext i; simp [addMask]
  have hv : ψ (addMask v (addMask h x)) = ψ x := by
    change ψ (addMask (vertical u).mask _) = _
    rw [←hp]
    exact congrArg ψ (hh x)
  change (Real.cos (Real.pi/4) : ℂ)*((Real.cos (Real.pi/4) : ℂ)*ψ x +
      Complex.I*(Real.sin (Real.pi/4) : ℂ)*ψ (addMask v x)) +
    Complex.I*(Real.sin (Real.pi/4) : ℂ)*((Real.cos (Real.pi/4) : ℂ)*ψ (addMask h x) +
      Complex.I*(Real.sin (Real.pi/4) : ℂ)*ψ (addMask v (addMask h x))) =
    Complex.I * ψ (addMask h x)
  rw [hv, ←hp x]
  exact quarter_amplitudes _ _

/-- The four equally likely choices of the two matched Pauli coins yield
an equal mixture of the original physical output and its translation. -/
theorem pauli_star_witness {L : ℕ} [NeZero L] (u : Site L) (ψ : State L)
    (hc : CutInvariant ψ) (x : Word L) :
    let h := (horizontal u).mask
    let v := (vertical u).mask
    (‖ψ x‖^2 + ‖ψ (addMask h x)‖^2 + ‖ψ (addMask v x)‖^2 +
       ‖ψ (addMask v (addMask h x))‖^2)/4 =
      (‖ψ x‖^2 + ‖ψ (addMask h x)‖^2)/2 := by
  dsimp only
  have hp := same_on_cut_invariant ψ hc u
  have hh : addMask (horizontal u).mask (addMask (horizontal u).mask x) = x := by
    funext i; simp [addMask]
  rw [←hp,←hp,hh]
  ring

/-- Rooted trees constructed by adjoining one new leaf. The root lies
outside the n readout bits. none points to the root, some i to an old face. -/
inductive RootTree : ℕ → Type
  | root : RootTree 0
  | leaf {n} (old : RootTree n) (parent : Option (Fin n)) : RootTree (n+1)

def parentMask {n : ℕ} (p : Option (Fin n)) (b : Bool) (i : Fin n) : Bool :=
  decide (p = some i) && b

/-- Edge choices to face flips. The new leaf is its edge bit; the parent is toggled
if that edge is selected. This equivalence includes a constructive inverse. -/
def treeIncidence {n : ℕ} : RootTree n → ((Fin n → Bool) ≃ (Fin n → Bool))
  | .root => Equiv.refl _
  | .leaf old parent => {
      toFun := fun e => Fin.cons (e 0)
        (addMask (parentMask parent (e 0)) (treeIncidence old (fun i => e i.succ)))
      invFun := fun y => Fin.cons (y 0) ((treeIncidence old).symm
        (addMask (parentMask parent (y 0)) (fun i => y i.succ)))
      left_inv := by
        intro e
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · simp only [Fin.cons_zero,Fin.cons_succ]
          have h {m : ℕ} (a b : Fin m → Bool) : addMask a (addMask a b) = b := by funext k; simp [addMask]
          rw [h,Equiv.symm_apply_apply]
      right_inv := by
        intro y
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · simp [addMask] }

theorem leaf_edge_bit {n : ℕ} (T : RootTree n) (p : Option (Fin n)) (e : Fin (n+1) → Bool) :
    treeIncidence (.leaf T p) e 0 = e 0 := rfl

end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.TorusPaths
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! Expansion into physical Pauli paths and the exact readout marginal
when each path has its own face string. -/
noncomputable section
namespace PeakedCircuits.Torus
open PeakedCircuits.Decoding
open scoped Classical

def Paths : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Paths n

instance pathsFinite : (n : ℕ) → Fintype (Paths n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := pathsFinite n; inferInstanceAs (Fintype (Bool × Paths n))

def pathCoeff {L : ℕ} : (gs : List (Gate L)) → Paths gs.length → ℂ
  | [], _ => 1
  | g::gs, e => (if e.1 then Complex.I * (Real.sin g.angle : ℂ) else (Real.cos g.angle : ℂ)) *
      pathCoeff gs e.2

def pathMask {L : ℕ} : (gs : List (Gate L)) → Paths gs.length → Word L
  | [], _ => fun _ => false
  | g::gs, e => if e.1 then addMask (pathMask gs e.2) g.op.mask else pathMask gs e.2

private theorem mask_assoc {α : Type*} (a b c : α → Bool) :
    addMask (addMask a b) c = addMask a (addMask b c) := by funext i; simp [addMask,Bool.xor_assoc]

theorem physical_path_expansion {L : ℕ} [NeZero L] (gs : List (Gate L)) (ψ : State L) (x : Word L) :
    circuit gs ψ x = ∑ e : Paths gs.length, pathCoeff gs e * ψ (addMask (pathMask gs e) x) := by
  induction gs generalizing x with
  | nil =>
    change ψ x = ∑ _e : Unit, 1 * ψ (fun i => false ^^ x i)
    have he : (fun i => false ^^ x i) = x := by funext i; cases x i <;> rfl
    simp

  | cons g gs ih =>
    have hr := congrArg (fun ψ : State L => ψ x) (circuit_rotate_comm gs g ψ)
    change circuit gs (rotate g ψ) x = _ at hr ⊢
    rw [hr]
    change (Real.cos g.angle : ℂ) * circuit gs ψ x + Complex.I*(Real.sin g.angle : ℂ) *
      circuit gs ψ (addMask g.op.mask x) = ∑ e : Bool × Paths gs.length,
      pathCoeff (g::gs) e * ψ (addMask (pathMask (g::gs) e) x)
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ih,ih,Finset.mul_sum, Finset.mul_sum]
    simp only [pathCoeff,pathMask,if_true,if_false,Bool.true_eq,Bool.false_eq_true,
      mask_assoc,mul_assoc]
    simp [mask_assoc]
    rw [add_comm]


def readFaces {L : ℕ} {B : Type*} (v : B ↪ Site L) (x : Word L) : B → Bool :=
  fun i => face x (v i)

theorem readFaces_add {L : ℕ} {B : Type*} (v : B ↪ Site L) (u x : Word L) :
    readFaces v (addMask u x) = addMask (readFaces v u) (readFaces v x) := by
  funext i; exact face_add u x (v i)

private theorem face_eq_of_shift_nonzero {L : ℕ} [NeZero L] {B : Type*}
    (v : B ↪ Site L) (ψ : State L) (hs : supported v (fun _ => false) ψ)
    (u x : Word L) (hx : ψ (addMask u x) ≠ 0) : readFaces v u = readFaces v x := by
  have h := hs _ hx
  change readFaces v (addMask u x) = (fun _ => false) at h
  rw [readFaces_add] at h
  funext i
  have h' := congrFun h i
  change ((readFaces v u i) ^^ (readFaces v x i)) = false at h'
  cases hu : readFaces v u i <;> cases hx : readFaces v x i <;> simp_all

def cellMass {L : ℕ} [NeZero L] {B : Type*} (v : B ↪ Site L) (y : B → Bool) (ψ : State L) : ℝ :=
  ∑ x, if readFaces v x = y then ‖ψ x‖^2 else 0

def xorEquiv {α : Type*} (u : α → Bool) : (α → Bool) ≃ (α → Bool) where
  toFun := addMask u
  invFun := addMask u
  left_inv x := by funext i; simp [addMask]
  right_inv x := by funext i; simp [addMask]

/-- If different Pauli paths have different face strings, their amplitudes have
disjoint support in the measured basis, even when the initial state has many
nonzero cut amplitudes. This proves equality with the matched Pauli mass. -/
theorem injective_path_mass {L : ℕ} [NeZero L] {B : Type*} (v : B ↪ Site L)
    (gs : List (Gate L)) (ψ : State L) (hs : supported v (fun _ => false) ψ) (hn : ‖ψ‖=1)
    (inj : Function.Injective (fun e => readFaces v (pathMask gs e))) (e : Paths gs.length) :
    cellMass v (readFaces v (pathMask gs e)) (circuit gs ψ) = ‖pathCoeff gs e‖^2 := by
  have hp (x : Word L) : (if readFaces v x = readFaces v (pathMask gs e)
      then ‖circuit gs ψ x‖^2 else 0) =
      ‖pathCoeff gs e‖^2 * ‖ψ (addMask (pathMask gs e) x)‖^2 := by
    by_cases h : readFaces v x = readFaces v (pathMask gs e)
    · rw [if_pos h,physical_path_expansion]
      rw [Finset.sum_eq_single e]
      · rw [norm_mul,mul_pow]
      · intro i _ hi
        have hz : ψ (addMask (pathMask gs i) x) = 0 := by
          by_contra hu
          exact hi (inj ((face_eq_of_shift_nonzero v ψ hs _ x hu).trans h))
        rw [hz,mul_zero]
      · simp
    · rw [if_neg h]
      have hz : ψ (addMask (pathMask gs e) x) = 0 := by
        by_contra hu
        exact h (face_eq_of_shift_nonzero v ψ hs _ x hu).symm
      simp [hz]
  unfold cellMass
  simp_rw [hp]
  rw [←Finset.mul_sum]
  have he := (xorEquiv (pathMask gs e)).sum_comp (fun x => ‖ψ x‖^2)
  change ∑ x, ‖ψ (addMask (pathMask gs e) x)‖^2 = _ at he
  rw [he,←PiLp.norm_sq_eq_of_L2 _,hn]
  simp

/-- Gate coefficients for the balanced tree edges. -/
theorem balanced_path_weight {L : ℕ} (gs : List (Gate L))
    (ht : ∀ g ∈ gs, g.angle = Real.pi/4) (e : Paths gs.length) :
    ‖pathCoeff gs e‖^2 = (1/2 : ℝ)^gs.length := by
  induction gs with
  | nil => simp [pathCoeff]
  | cons g gs ih =>
    have H := ih (fun j h => ht j (by simp [h])) e.2
    have ha := ht g (by simp)
    have hsq : (Real.sqrt 2/2 : ℝ)^2 = 1/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    rw [pathCoeff,norm_mul,mul_pow,H,List.length_cons, pow_succ (1/2 : ℝ) gs.length]
    cases e.1 <;> simp only [ha,Real.sin_pi_div_four,Real.cos_pi_div_four,if_true,if_false,
      Bool.true_eq,Bool.false_eq_true,norm_mul,Complex.norm_real,Complex.norm_I,Real.norm_eq_abs,
      one_mul,sq_abs,hsq,mul_comm]

/-- The unique leaf edge is biased and all remaining edges are balanced. -/
theorem biased_leaf_path_weight {L : ℕ} (g : Gate L) (gs : List (Gate L)) (hg : g.angle = Real.pi/6)
    (ht : ∀ j ∈ gs, j.angle = Real.pi/4) (e : Paths (g::gs).length) :
    ‖pathCoeff (g::gs) e‖^2 = (if e.1 then 1/4 else 3/4) * (1/2 : ℝ)^gs.length := by
  rw [pathCoeff,norm_mul,mul_pow,balanced_path_weight gs ht]
  have hsq : (Real.sqrt 3/2 : ℝ)^2 = 3/4 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  cases e.1 <;> simp only [hg,Real.sin_pi_div_six,Real.cos_pi_div_six,if_true,if_false,
    Bool.true_eq,Bool.false_eq_true,norm_mul,Complex.norm_real,Complex.norm_I,Real.norm_eq_abs,
    one_mul,sq_abs,hsq] <;> ring

end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.TorusOffPeak
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! Appendix G witness, evaluated on the physical coherent circuit and independent Pauli coins. -/
noncomputable section
namespace PeakedCircuits.Torus
open PeakedCircuits.Decoding
open scoped Classical

def rawPauli {L : ℕ} [NeZero L] (gs : List (Gate L)) (ψ : State L) (x : Word L) : ℝ :=
  ∑ e : Paths gs.length, ‖pathCoeff gs e‖^2 * ‖ψ (addMask (pathMask gs e) x)‖^2

/-- A bijective measured incidence map also gives equality of the *raw* output laws
before the two vertex rotations, even when the input is a superposition of cuts. -/
theorem raw_tree_equality {L : ℕ} [NeZero L] {B : Type*} (v : B ↪ Site L)
    (gs : List (Gate L)) (ψ : State L) (hs : supported v (fun _ => false) ψ)
    (hbij : Function.Bijective (fun e => readFaces v (pathMask gs e))) (x : Word L) :
    rawPauli gs ψ x = ‖circuit gs ψ x‖^2 := by
  obtain ⟨e,he⟩ := hbij.2 (readFaces v x)
  have hz (j : Paths gs.length) (hj : j ≠ e) : ψ (addMask (pathMask gs j) x) = 0 := by
    by_contra h
    have hface := hs _ h
    change readFaces v (addMask (pathMask gs j) x) = (fun _ => false) at hface
    rw [readFaces_add] at hface
    apply hj
    apply hbij.1
    rw [he]
    funext i
    have h' := congrFun hface i
    change ((readFaces v (pathMask gs j) i) ^^ (readFaces v x i)) = false at h'
    cases hi : readFaces v (pathMask gs j) i <;> cases hx : readFaces v x i <;> simp_all
  unfold rawPauli
  rw [physical_path_expansion, Finset.sum_eq_single e, Finset.sum_eq_single e]
  · rw [norm_mul,mul_pow]
  all_goals first | (intro j _ hj; simp [hz j hj]) | simp

def lawCell {L : ℕ} [NeZero L] {B : Type*} (v : B ↪ Site L) (y : B → Bool)
    (law : Word L → ℝ) : ℝ := ∑ x, if readFaces v x = y then law x else 0

private theorem eq_xor_iff {α : Type*} (p q r : α → Bool) :
    addMask p q = r ↔ q = addMask p r := by
  have h (s : α → Bool) : addMask p (addMask p s) = s := by funext i; simp [addMask]
  refine ⟨fun he => ?_,fun he => ?_⟩
  · rw [←he,h]
  · rw [he,h]

theorem shifted_cell {L : ℕ} [NeZero L] {B : Type*} (v : B ↪ Site L) (y : B → Bool)
    (u : Word L) (law : Word L → ℝ) :
    lawCell v y (fun x => law (addMask u x)) = lawCell v (addMask (readFaces v u) y) law := by
  unfold lawCell
  apply Fintype.sum_equiv (xorEquiv u)
  intro x
  change (if readFaces v x = y then law (addMask u x) else 0) =
    (if readFaces v (addMask u x) = addMask (readFaces v u) y then law (addMask u x) else 0)
  rw [readFaces_add]
  have he : addMask (readFaces v u) (readFaces v x) = addMask (readFaces v u) y ↔ readFaces v x = y :=
    (xorEquiv (readFaces v u)).injective.eq_iff
  simp only [he]

def pauliPost {L : ℕ} (u : Site L) (p : Word L → ℝ) (x : Word L) : ℝ :=
  let h := (horizontal u).mask
  let v := (vertical u).mask
  (p x + p (addMask h x) + p (addMask v x) + p (addMask v (addMask h x))) / 4

/-- Both final block probabilities computed directly from the two physical laws. -/
theorem star_block_laws {L : ℕ} [NeZero L] {B : Type*} (v : B ↪ Site L)
    (gs : List (Gate L)) (hbij : Function.Bijective (fun e => readFaces v (pathMask gs e)))
    (u : Site L) (y : B → Bool) :
    let ψ := circuit gs (input L)
    let y' := addMask (readFaces v (horizontal u).mask) y
    cellMass v y (rotate (quarter (horizontal u)) (rotate (quarter (vertical u)) ψ)) =
        cellMass v y' ψ ∧
    lawCell v y (pauliPost u (rawPauli gs (input L))) =
        (cellMass v y ψ + cellMass v y' ψ)/2 := by
  dsimp only
  let ψ := circuit gs (input L)
  let p := fun x : Word L => ‖ψ x‖^2
  have hcoh := coherent_star_witness u gs
  dsimp only at hcoh
  have hraw : rawPauli gs (input L) = p := funext (raw_tree_equality v _ _ (input_supported _) hbij)
  have hpa (x : Word L) : pauliPost u p x = (p x + p (addMask (horizontal u).mask x))/2 :=
    pauli_star_witness u ψ (invariant_rotations _ input_cut_invariant _) x
  have hshift := shifted_cell v y (horizontal u).mask p
  constructor
  · rw [hcoh]
    change (∑ x, if readFaces v x = y then ‖Complex.I * ψ (addMask (horizontal u).mask x)‖^2 else 0) = _
    simp only [norm_mul,Complex.norm_I,one_mul]
    exact hshift
  · rw [hraw]
    calc
      _ = (lawCell v y p + lawCell v y (fun x => p (addMask (horizontal u).mask x)))/2 := by
        unfold lawCell
        rw [←Finset.sum_add_distrib,Finset.sum_div]
        apply Finset.sum_congr rfl
        intro x _
        split <;> simp [hpa x]
      _ = _ := by rw [hshift]; rfl

private theorem witness_tree_cell {L : ℕ} [NeZero L] {B : Type*} (v : B ↪ Site L)
    (g : Gate L) (gs : List (Gate L)) (hg : g.angle = Real.pi/6)
    (ht : ∀ j ∈ gs, j.angle = Real.pi/4) (leaf : B)
    (hbij : Function.Bijective (fun e => readFaces v (pathMask (g::gs) e)))
    (hbit : ∀ e : Paths (g::gs).length, readFaces v (pathMask (g::gs) e) leaf = e.1)
    (y : B → Bool) : cellMass v y (circuit (g::gs) (input L)) =
       (if y leaf then 1/4 else 3/4) * (1/2 : ℝ)^gs.length := by
  obtain ⟨e,he⟩ := hbij.2 y
  change readFaces v (pathMask (g::gs) e) = y at he
  rw [←he,injective_path_mass v _ _ (input_supported _) (input_normalized _) hbij.1,
    biased_leaf_path_weight g gs hg ht, hbit]

/-- The tree leaves one biased face. The physical star swaps its probabilities
coherently and averages them stochastically. The determinant has size
2^(-2b), with b equal to one plus the number of balanced edges. -/
theorem physical_witness_determinant {L : ℕ} [NeZero L] {B : Type*} (v : B ↪ Site L)
    (g : Gate L) (gs : List (Gate L)) (hg : g.angle = Real.pi/6)
    (ht : ∀ j ∈ gs, j.angle = Real.pi/4) (leaf : B)
    (hbij : Function.Bijective (fun e => readFaces v (pathMask (g::gs) e)))
    (hbit : ∀ e : Paths (g::gs).length, readFaces v (pathMask (g::gs) e) leaf = e.1)
    (u : Site L) (hflip : face (horizontal u).mask (v leaf) = true) (y : B → Bool) :
    let ψ := circuit (g::gs) (input L)
    let P := fun z => cellMass v z (rotate (quarter (horizontal u)) (rotate (quarter (vertical u)) ψ))
    let Q := fun z => lawCell v z (pauliPost u (rawPauli (g::gs) (input L)))
    |P y * Q (complement y) - P (complement y) * Q y| = ((1/2 : ℝ)^(gs.length+1))^2 := by
  dsimp only
  have H := star_block_laws v _ hbij u y
  have K := star_block_laws v _ hbij u (complement y)
  dsimp only at H K
  rw [H.1,K.1,H.2,K.2]
  simp_rw [witness_tree_cell v g gs hg ht leaf hbij hbit]
  change readFaces v (horizontal u).mask leaf = true at hflip
  simp only [addMask,complement,hflip,Bool.true_xor,Bool.not_not]
  have casesBit : y leaf = false ∨ y leaf = true := (Bool.eq_false_or_eq_true _).symm
  rcases casesBit with h | h <;> simp only [h,Bool.not_false,Bool.not_true,Bool.true_eq,
    Bool.false_eq_true,if_false,if_true,pow_succ (1/2 : ℝ) gs.length]
  all_goals
    first | rw [abs_of_nonpos (by nlinarith [sq_nonneg ((1/2 : ℝ)^gs.length)])] | rw [abs_of_nonneg (by nlinarith [sq_nonneg ((1/2 : ℝ)^gs.length)])]
    ring

end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.TorusAngleDegree
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace PeakedCircuits.Torus
open PeakedCircuits.AngleDegree PeakedCircuits.SmallBall PeakedCircuits.Decoding
open scoped ComplexConjugate BigOperators
noncomputable section

structure VariableGate (L : ℕ) where
  op : Fault L
  offset : ℝ
  dir : Direction

def VariableGate.atAngle {L : ℕ} (g : VariableGate L) (t : ℝ) : Gate L :=
  ⟨g.op,angle g.offset g.dir t⟩

def gateList {L : ℕ} (gs : List (VariableGate L)) (t : ℝ) : List (Gate L) :=
  gs.map (fun g => g.atAngle t)

def occurrences {L : ℕ} (gs : List (VariableGate L)) : ℕ := (gs.map (fun g => order g.dir)).sum

theorem mix_density (a : ℝ) (v u w z : ℂ) :
    ((Real.cos a : ℂ)*v+Complex.I*(Real.sin a : ℂ)*u) *
      conj ((Real.cos a : ℂ)*w+Complex.I*(Real.sin a : ℂ)*z) =
    (Real.cos a : ℂ)^2*(v*conj w) + (Real.sin a : ℂ)^2*(u*conj z) +
      (Complex.I*(Real.sin a : ℂ)*(Real.cos a : ℂ))*(u*conj w-v*conj z) := by
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  linear_combination (norm := ring_nf) -(Real.sin a : ℂ)^2*u*conj z*(Complex.I_sq)

/-- Every coherent density entry is a Laurent polynomial of order at most the
number of compiled rotations that contain the selected original angle. -/
theorem coherent_density_degree {L : ℕ} [NeZero L] (gs : List (VariableGate L)) (ψ : State L)
    (x y : Word L) :
    Band (occurrences gs) (fun t => circuit (gateList gs t) ψ x * conj (circuit (gateList gs t) ψ y)) := by
  induction gs generalizing x y with
  | nil => exact Band.const 0 (ψ x * conj (ψ y))
  | cons g gs ih =>
    let u := addMask g.op.mask x
    let z := addMask g.op.mask y
    obtain ⟨hc,hs,hi⟩ := band_channel_factors g.offset g.dir
    have h := ((hc.mul (ih x y)).add (hs.mul (ih u z))).add
      (hi.mul ((ih u y).sub (ih x z)))
    convert h using 1
    all_goals first | rfl | skip
    funext t
    have ex (v : Word L) :
        circuit (gateList (g::gs) t) ψ v =
          (Real.cos (angle g.offset g.dir t) : ℂ)*circuit (gateList gs t) ψ v +
          Complex.I*(Real.sin (angle g.offset g.dir t) : ℂ)*circuit (gateList gs t) ψ (addMask g.op.mask v) :=
      congrArg (fun φ : State L => φ v) (circuit_rotate_comm (gateList gs t) (g.atAngle t) ψ)
    rw [ex x,ex y]
    apply mix_density

private theorem mask_reorder {V : Type*} (a b c : V → Bool) :
    addMask (addMask a b) c = addMask a (addMask b c) := by funext i; simp [addMask,Bool.xor_assoc]

/-- Independent Pauli faults obey a two-branch recursion on the readout distribution. -/
theorem rawPauli_cons {L : ℕ} [NeZero L] (g : Gate L) (gs : List (Gate L)) (ψ : State L)
    (x : Word L) :
    rawPauli (g::gs) ψ x = Real.cos g.angle^2 * rawPauli gs ψ x +
      Real.sin g.angle^2 * rawPauli gs ψ (addMask g.op.mask x) := by
  unfold rawPauli
  change (∑ e : Bool × Paths gs.length, _) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum, Finset.mul_sum]
  simp only [pathCoeff, pathMask, if_true, if_false, Bool.true_eq,Bool.false_eq_true,
      mask_reorder,norm_mul,mul_pow,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,sq_abs,one_pow,one_mul]
  rw [add_comm]
  apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro e _ <;> try dsimp <;> try rw [mask_reorder]
  all_goals ring

theorem pauli_density_degree {L : ℕ} [NeZero L] (gs : List (VariableGate L)) (ψ : State L) (x : Word L) :
    Band (occurrences gs) (fun t => (rawPauli (gateList gs t) ψ x : ℂ)) := by
  induction gs generalizing x with
  | nil => exact Band.const 0 (rawPauli [] ψ x : ℂ)
  | cons g gs ih =>
    obtain ⟨hc,hs,_⟩ := band_channel_factors g.offset g.dir
    have h := (hc.mul (ih x)).add (hs.mul (ih (addMask g.op.mask x)))
    convert h using 1
    all_goals first | rfl | skip
    funext t
    simp [gateList, rawPauli_cons,VariableGate.atAngle,Complex.ofReal_pow]

private theorem norm_sq_complex (z : ℂ) : (‖z‖^2 : ℝ) = (z * conj z : ℂ) := by
  rw [Complex.sq_norm,Complex.mul_conj]

/-- Coarse graining onto any event preserves the degree. In particular this can
be a decoder failure event or a specified face string. -/
theorem event_degree {L : ℕ} [NeZero L] (gs : List (VariableGate L)) (ψ : State L)
    (event : Word L → Bool) :
    Band (occurrences gs) (fun t =>
      ((∑ x, if event x then ‖circuit (gateList gs t) ψ x‖^2 else 0 : ℝ) : ℂ)) ∧
    Band (occurrences gs) (fun t =>
      ((∑ x, if event x then rawPauli (gateList gs t) ψ x else 0 : ℝ) : ℂ)) := by
  push_cast
  constructor
  · apply Band.sum
    intro x _
    cases hx : event x with
    | false => simpa [hx] using Band.const (occurrences gs) 0
    | true =>
      simpa only [hx, if_true, norm_sq_complex] using coherent_density_degree gs ψ x x
  · apply Band.sum
    intro x _
    cases hx : event x with
    | false => simpa [hx] using Band.const (occurrences gs) 0
    | true => simpa [hx] using pauli_density_degree gs ψ x

end
end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.Fourier
section

open scoped BigOperators Matrix

namespace PeakedCircuits.Fourier

noncomputable section

def parity (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

def marginal {X S : Type*} [Fintype X] [DecidableEq S]
    (label : X → S) (p : X → ℝ) (s : S) : ℝ :=
  ∑ x, if label x = s then p x else 0

theorem marginal_mean {X S : Type*} [Fintype X] [Fintype S] [DecidableEq S]
    (label : X → S) (p : X → ℝ) (f : S → ℝ) :
    (∑ s, marginal label p s * f s) = ∑ x, p x * f (label x) := by
  unfold marginal
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- The Fourier coefficient of the syndrome law is the physical parity
mean at the support given by the transpose of the check matrix. -/
theorem syndrome_fourier_mean {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (H : Matrix I J (ZMod 2)) (u : I → ZMod 2) (p : (J → ZMod 2) → ℝ) :
    (∑ s : I → ZMod 2, marginal (fun x => H *ᵥ x) p s * parity (u ⬝ᵥ s)) =
      ∑ x : J → ZMod 2, p x * parity ((Hᵀ *ᵥ u) ⬝ᵥ x) := by
  rw [marginal_mean]
  have h := Matrix.vecMul_transpose Hᵀ u
  rw [Matrix.transpose_transpose] at h
  simp_rw [Matrix.dotProduct_mulVec, h]

def transform {X D : Type*} [Fintype X] (a : D → X → ℝ) (p : X → ℝ) (z : D) :
    ℝ := ∑ x, p x * a z x

/-- Unnormalized Parseval for a finite character table with column
orthogonality. The premise records the normalization of the table. -/
theorem parseval {X D : Type*} [Fintype X] [Fintype D] [DecidableEq X]
    (a : D → X → ℝ) (p : X → ℝ) (N : ℝ)
    (horth : ∀ x y, (∑ z, a z x * a z y) = if x = y then N else 0) :
    (∑ z, transform a p z ^ 2) = N * ∑ x, (p x) ^ 2 := by
  unfold transform
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x, ∑ y, ∑ z, (p x * p y) * (a z x * a z y) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = ∑ x, ∑ y, (p x * p y) * (if x = y then N else 0) := by
      simp_rw [← Finset.mul_sum, horth]
    _ = _ := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      apply Finset.sum_congr rfl
      intro x _
      ring

end

end PeakedCircuits.Fourier
end

-- Source module: PeakedCircuits.TorusInput
section

/-! Identifies the explicit X-readout cut superposition with the computational
basis equal superposition over the dual code (the cycle space). -/
noncomputable section
namespace PeakedCircuits.Torus
open Decoding
open scoped Classical

def binarySign (a b : Bool) : ℝ := if a && b then -1 else 1

def character {E : Type*} [Fintype E] [DecidableEq E] (x y : E → Bool) : ℝ :=
  ∏ i, binarySign (x i) (y i)

theorem character_comm {E : Type*} [Fintype E] [DecidableEq E] (x y : E → Bool) :
    character x y = character y x := by
  apply Finset.prod_congr rfl
  intro i _
  cases x i <;> cases y i <;> rfl

theorem character_add {E : Type*} [Fintype E] [DecidableEq E] (a x y : E → Bool) :
    character a (addMask x y) = character a x * character a y := by
  unfold character
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change binarySign (a i) (x i ^^ y i) = _
  cases a i <;> cases x i <;> cases y i <;> norm_num [binarySign]

theorem char_squares {E : Type*} [Fintype E] [DecidableEq E] (x y : E → Bool) : character x y ^2 = 1 := by
  unfold character
  rw [←Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  cases x i <;> cases y i <;> norm_num [binarySign]

theorem char_orthogonality {E : Type*} [Fintype E] [DecidableEq E] (x y : E → Bool) :
    (∑ z, character z x * character z y) =
      if x=y then (2:ℝ)^Fintype.card E else 0 := by
  have hb (a b : Bool) : (∑ t : Bool, binarySign t a * binarySign t b) = if a=b then 2 else 0 := by
    cases a <;> cases b <;> norm_num [Fintype.sum_bool,binarySign]
  unfold character
  simp_rw [←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun i (t:Bool) => binarySign t (x i)*binarySign t (y i))]
  simp_rw [hb]
  split_ifs with h
  · subst y; simp
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ _) (if_neg hi)

/-- Computational labels orthogonal to every cut. -/
def cycles (L : ℕ) [NeZero L] : Finset (Word L) :=
  Finset.univ.filter (fun z => ∀ a : Site L → Bool, character z (cut a) = 1)

theorem cut_shift_mem {L : ℕ} [NeZero L] (a : Site L → Bool) (x : Word L) :
    addMask (cut a) x ∈ cuts L ↔ x ∈ cuts L := by
  have hi (w : Word L) (hw : w ∈ cuts L) : addMask (cut a) w ∈ cuts L := by
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hw
    refine Finset.mem_image.mpr ⟨addMask a b,Finset.mem_univ _,?_⟩
    funext e; obtain ⟨d,u⟩ := e
    simp only [cut,addMask,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
  refine ⟨fun h => ?_,hi x⟩
  have hh := hi _ h
  have he : addMask (cut a) (addMask (cut a) x) = x := by funext i; simp [addMask]
  rwa [he] at hh

theorem cut_fourier_sum {L : ℕ} [NeZero L] (z : Word L) :
    (∑ x : Word L, if x ∈ cuts L then character z x else 0) =
      if z ∈ cycles L then ((cuts L).card : ℝ) else 0 := by
  by_cases h : z ∈ cycles L
  · rw [if_pos h]
    have hz := (Finset.mem_filter.mp h).2
    calc
      _ = ∑ x : Word L, (if x ∈ cuts L then (1:ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x ∈ cuts L
        · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
          rw [if_pos hx,if_pos hx,hz a]
        · simp [hx]
      _ = _ := by simp
  · rw [if_neg h]
    obtain ⟨a,ha⟩ : ∃ a : Site L → Bool, character z (cut a) ≠ 1 := by simpa [cycles] using h
    have hs := char_squares z (cut a)
    have hneg : character z (cut a) = -1 := (sq_eq_one_iff.mp hs).resolve_left ha
    let g := fun x : Word L => if x ∈ cuts L then character z x else 0
    let e : Word L ≃ Word L := {
      toFun := addMask (cut a), invFun := addMask (cut a)
      left_inv := by intro x; funext i; simp [addMask]
      right_inv := by intro x; funext i; simp [addMask] }
    have hfl (x : Word L) : g (e x) = -g x := by
      change (if addMask (cut a) x ∈ cuts L then character z (addMask (cut a) x) else 0) = _
      simp only [cut_shift_mem,character_add,hneg]
      dsimp [g]; split <;> simp_all
    have hsum := e.sum_comp g
    simp_rw [hfl] at hsum
    rw [Finset.sum_neg_distrib] at hsum
    change ∑ x, g x = 0; linarith

def uniformAmp {E : Type*} [Fintype E] [DecidableEq E] (s : Finset E) (x : E) : ℝ :=
  if x∈s then (Real.sqrt (s.card:ℝ))⁻¹ else 0

def hadamard {E : Type*} [Fintype E] [DecidableEq E] (a : (E → Bool) → ℝ) (z : E → Bool) : ℝ :=
  (Real.sqrt ((2:ℝ)^Fintype.card E))⁻¹ * Fourier.transform character a z

private theorem input_coord {L : ℕ} [NeZero L] (x : Word L) :
    input L x = (uniformAmp (cuts L) x : ℝ) := by
  by_cases h : x∈cuts L <;> simp [input,uniformAmp,h]

theorem uniformAmp_norm {E : Type*} [Fintype E] [DecidableEq E] (s : Finset E) (h : s.Nonempty) :
    ∑ x, uniformAmp s x ^2 = 1 := by
  have hpos : (0:ℝ)< s.card := by exact_mod_cast h.card_pos
  have he (x : E) : uniformAmp s x ^2 = if x∈s then (s.card:ℝ)⁻¹ else 0 := by
    by_cases h : x∈s <;> simp [uniformAmp,h,inv_pow,Real.sq_sqrt hpos.le]
  simp_rw [he]; simp [←Finset.sum_filter,hpos.ne']

theorem hadamard_norm {E : Type*} [Fintype E] [DecidableEq E] (a : (E → Bool) → ℝ) :
    ∑ z, (hadamard a z)^2 = ∑ z, (a z)^2 := by
  have hp : (0:ℝ)<2^Fintype.card E := by positivity
  simp only [hadamard,mul_pow,←Finset.mul_sum]
  rw [Fourier.parseval character a _ char_orthogonality,inv_pow,Real.sq_sqrt hp.le]
  field_simp

theorem hadamard_twice {E : Type*} [Fintype E] [DecidableEq E] (a : (E → Bool) → ℝ) (x : E → Bool) :
    hadamard (hadamard a) x = a x := by
  let N := (2:ℝ)^Fintype.card E
  have hp : 0< N := by dsimp [N]; positivity
  have ho (y : E → Bool) : ∑ z, character z y * character x z = if y=x then N else 0 := by
    simp_rw [character_comm x]
    exact char_orthogonality y x
  unfold hadamard Fourier.transform
  change (Real.sqrt N)⁻¹ * (∑ i, ((Real.sqrt N)⁻¹ * ∑ z, a z * character i z) * character x i) = _
  simp_rw [mul_assoc,←Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc,←Finset.mul_sum,ho]
  simp [mul_ite,←mul_assoc,←mul_pow,←sq,inv_pow,Real.sq_sqrt hp.le,hp.ne']
  field_simp

theorem cut_to_cycle_input {L : ℕ} [NeZero L] (z : Word L) :
    hadamard (uniformAmp (cuts L)) z = uniformAmp (cycles L) z := by
  let A := (Real.sqrt ((2:ℝ)^Fintype.card (Edge L)))⁻¹ *
    ((cuts L).card * (Real.sqrt ((cuts L).card:ℝ))⁻¹)
  have he (z : Word L) : hadamard (uniformAmp (cuts L)) z = if z∈cycles L then A else 0 := by
    unfold hadamard Fourier.transform uniformAmp
    have eq (x : Word L) : (if x∈cuts L then (Real.sqrt ((cuts L).card:ℝ))⁻¹ else 0) * character z x =
        (if x∈cuts L then character z x else 0)*(Real.sqrt ((cuts L).card:ℝ))⁻¹ := by
      split <;> ring
    simp_rw [eq]; rw [←Finset.sum_mul,cut_fourier_sum]
    by_cases hz : z∈cycles L <;> simp [hz,A]
  have hc : (cuts L).Nonempty := ⟨cut (fun _ => false), Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hnorm := (hadamard_norm (uniformAmp (cuts L))).trans (uniformAmp_norm _ hc)
  simp_rw [he,ite_pow,zero_pow (by decide : 2≠0)] at hnorm
  simp [←Finset.sum_filter] at hnorm
  have hA' : Real.sqrt ((cycles L).card:ℝ) * A = 1 := by
    have hz := Real.sq_sqrt ((by positivity : (0:ℝ) ≤ (cycles L).card))
    have hh : (Real.sqrt ((cycles L).card:ℝ) * A)^2 = 1 := by
      rw [mul_pow,hz]; exact hnorm
    exact (sq_eq_one_iff.mp hh).resolve_right (by nlinarith [mul_nonneg (Real.sqrt_nonneg ((cycles L).card:ℝ)) hA])
  rw [he]; by_cases h : z ∈ cycles L
  · simp only [uniformAmp,if_pos h]
    apply Eq.symm; exact inv_eq_of_mul_eq_one_right hA'
  · simp [uniformAmp,h]

/-- The X readout amplitude of the normalized computational logical-plus
state is the normalized cut amplitude used by the physical circuit proofs. -/
theorem cycle_state_x_readout {L : ℕ} [NeZero L] (x : Word L) :
    (hadamard (uniformAmp (cycles L)) x : ℂ) = input L x := by
  have he : hadamard (uniformAmp (cuts L)) = uniformAmp (cycles L) := funext cut_to_cycle_input
  rw [←he,hadamard_twice,input_coord]

end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.TorusMean
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace PeakedCircuits.Torus
open PeakedCircuits.Decoding
open scoped ComplexConjugate Classical
noncomputable section

def signedSum {L : ℕ} [NeZero L] (z : Word L) (f : Word L → ℂ) : ℂ :=
  ∑ x, (character z x : ℂ)*f x

private theorem translate_sum {L : ℕ} [NeZero L] (z g : Word L) (f : Word L → ℂ) :
    signedSum z (fun x => f (addMask g x)) = (character z g : ℂ)*signedSum z f := by
  unfold signedSum
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (xorEquiv g)
  intro x
  have hc : (character z g : ℂ)^2=1 := by exact_mod_cast char_squares z g
  change _ = _*((character z (addMask g x):ℂ)*f _)
  rw [character_add,Complex.ofReal_mul]
  change _ = _*(_*f (addMask g x))
  linear_combination (norm := ring) -(character z x:ℂ)*f (addMask g x)*hc

def correlation {L : ℕ} [NeZero L] (z d : Word L) (ψ : State L) :=
  signedSum z (fun x => ψ (addMask d x)*conj (ψ x))

private theorem mean_mask_assoc {L : ℕ} (a b x : Word L) :
    addMask a (addMask b x) = addMask (addMask a b) x := by
  funext i; simp only [addMask,Bool.xor_assoc]

private theorem mask_swap {L : ℕ} (a b x : Word L) :
    addMask a (addMask b x) = addMask b (addMask a x) := by
  funext i; simp [addMask,Bool.xor_left_comm]

private theorem mask_cancel {L : ℕ} (a b x : Word L) :
    addMask (addMask a b) (addMask b x) = addMask a x := by funext i; simp [addMask,Bool.xor_assoc]

theorem correlation_rotate {L : ℕ} [NeZero L] (z d : Word L) (g : Gate L) (ψ : State L) :
    correlation z d (rotate g ψ) =
      if character z g.op.mask = 1 then correlation z d ψ
      else (Real.cos (2*g.angle):ℂ)*correlation z d ψ +
        Complex.I*(Real.sin (2*g.angle):ℂ)*correlation z (addMask d g.op.mask) ψ := by
  let m := g.op.mask
  let A := fun x : Word L => ψ (addMask d x)*conj (ψ x)
  let B := fun x : Word L => ψ (addMask (addMask d m) x)*conj (ψ x)
  let c : ℂ := Real.cos g.angle
  let t : ℂ := Real.sin g.angle
  have hc : t^2+c^2=1 := by dsimp [t,c]; exact_mod_cast Real.sin_sq_add_cos_sq g.angle
  have ex (x : Word L) : rotate g ψ (addMask d x)*conj (rotate g ψ x) =
      c^2*A x+t^2*A (addMask m x)+Complex.I*t*c*(B x-B (addMask m x)) := by
    change (c*ψ (addMask d x)+Complex.I*t*ψ (addMask m (addMask d x)))*
      conj (c*ψ x+Complex.I*t*ψ (addMask m x)) = _
    dsimp only [c,t]
    rw [mix_density]
    dsimp only [A,B]
    rw [mask_cancel,←mean_mask_assoc,mask_swap m d]
  have comb : correlation z d (rotate g ψ) =
      c^2*signedSum z A+t^2*signedSum z (fun x => A (addMask m x)) +
        Complex.I*t*c*(signedSum z B - signedSum z (fun x => B (addMask m x))) := by
    unfold correlation signedSum
    simp only [ex,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _; ring
  rw [comb,translate_sum,translate_sum]
  change _ = if character z m = 1 then signedSum z A else _*signedSum z A+_*_*signedSum z B
  split_ifs with h
  · rw [h]; push_cast; linear_combination (norm := ring) signedSum z A * hc
  · have hn : character z m = -1 := by
      rcases sq_eq_one_iff.mp (char_squares z m) with h'|h'
      · contradiction
      · exact h'
    rw [hn,Real.cos_two_mul,Real.sin_two_mul]
    simp only [Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow]
    dsimp only [c,t] at *
    linear_combination (norm := ring) -signedSum z A * hc

/-- Exact local expansion: a commuting generator contributes one branch.
An anticommuting generator contributes the cosine branch and the shifted sine
branch. At a leaf the interference term survives precisely for a cut. -/
def meanExpansion {L : ℕ} [NeZero L] (z : Word L) (leaf : Word L → ℂ) :
    List (Gate L) → Word L → ℂ
  | [],d => leaf d
  | g::gs,d => if character z g.op.mask=1 then meanExpansion z leaf gs d else
      (Real.cos (2*g.angle):ℂ)*meanExpansion z leaf gs d +
        Complex.I*(Real.sin (2*g.angle):ℂ)*meanExpansion z leaf gs (addMask d g.op.mask)

theorem coherent_expansion {L : ℕ} [NeZero L] (z : Word L) (gs : List (Gate L)) (ψ : State L) (d : Word L) :
    correlation z d (circuit gs ψ) = meanExpansion z (fun m => correlation z m ψ) gs d := by
  induction gs generalizing d with
  | nil => rfl
  | cons g gs ih =>
    change correlation _ _ (circuit gs (rotate g ψ)) = _
    rw [circuit_rotate_comm,correlation_rotate]; simp only [ih,meanExpansion]

/-- The terminal overlap after all rotations have been expanded. -/
theorem cut_leaf {L : ℕ} [NeZero L] (z d : Word L) (hz : z∈cycles L) :
    correlation z d (input L) = if d∈cuts L then 1 else 0 := by
  have zz := (Finset.mem_filter.mp hz).2
  by_cases hd : d∈cuts L
  · rw [if_pos hd]
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hd
    unfold correlation signedSum
    rw [show (1:ℂ) = ↑(∑ x, ‖input L x‖^2) by
      rw [←PiLp.norm_sq_eq_of_L2, input_normalized]; norm_num, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only
    rw [input_cut_invariant a x,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    by_cases hx : x∈cuts L
    · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
      simp [zz]
    · simp [input,hx]
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x∈cuts L
    · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
      have comm : addMask d (cut b) = addMask (cut b) d := by funext i; simp [addMask,Bool.xor_comm]
      have hno : addMask d (cut b) ∉ cuts L := by rw [comm,cut_shift_mem]; exact hd
      simp [input,hno]
    · simp [input,hx]

/-- Starting with the logical-plus state, the parity measured at the output
is the finite sine/cosine expansion with cut membership at its leaves. -/
theorem physical_parity_mean {L : ℕ} [NeZero L] (z : Word L) (gs : List (Gate L)) (hz : z∈cycles L) :
    (∑ x, (character z x:ℂ)*(‖circuit gs (input L) x‖^2:ℝ)) =
      meanExpansion z (fun d => if d∈cuts L then 1 else 0) gs (fun _ => false) := by
  rw [←show (fun d => correlation z d (input L)) = (fun d => if d∈cuts L then 1 else 0) by
    funext d; exact cut_leaf z d hz,←coherent_expansion]
  unfold correlation signedSum
  apply Finset.sum_congr rfl
  intro x _
  have he : addMask (fun _ => false) x = x := by funext i; simp [addMask]
  dsimp only
  rw [he,Complex.mul_conj,Complex.normSq_eq_norm_sq]


def pauliFactors {L : ℕ} [NeZero L] (z : Word L) (gs : List (Gate L)) : ℝ :=
  (gs.map fun g => if character z g.op.mask=1 then 1 else Real.cos (2*g.angle)).prod

private theorem pauli_character_step {L : ℕ} [NeZero L] (z : Word L) (g : Gate L) (gs : List (Gate L)) (ψ : State L) :
    signedSum z (fun x => ↑(rawPauli (g::gs) ψ x)) =
      (if character z g.op.mask=1 then 1 else (Real.cos (2*g.angle):ℂ)) *
        signedSum z (fun x => ↑(rawPauli gs ψ x)) := by
  let P := fun x => (rawPauli gs ψ x : ℂ)
  have ex : signedSum z (fun x => ↑(rawPauli (g::gs) ψ x)) =
      (Real.cos g.angle:ℂ)^2*signedSum z P +
      (Real.sin g.angle:ℂ)^2*signedSum z (fun x => P (addMask g.op.mask x)) := by
    unfold signedSum
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp only [rawPauli_cons,P,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  have hc : (Real.sin g.angle:ℂ)^2+(Real.cos g.angle:ℂ)^2=1 := by exact_mod_cast Real.sin_sq_add_cos_sq g.angle
  rw [ex,translate_sum]
  change _ = _*signedSum z P
  split_ifs with h
  · rw [h]; simp only [Complex.ofReal_one]; linear_combination (norm := ring) signedSum z P * hc
  · have hm : character z g.op.mask = -1 := (sq_eq_one_iff.mp (char_squares _ _)).resolve_left h
    rw [hm,Real.cos_two_mul]
    simp only [Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_ofNat]
    linear_combination (norm := ring) -signedSum z P * hc

theorem matched_pauli_parity_mean {L : ℕ} [NeZero L] (z : Word L) (gs : List (Gate L)) (hz : z∈cycles L) :
    signedSum z (fun x => (rawPauli gs (input L) x:ℂ)) = (pauliFactors z gs:ℂ) := by
  induction gs with
  | nil =>
    have h := physical_parity_mean z [] hz
    have h0 : (fun _ : Edge L => false) ∈ cuts L := by
      exact Finset.mem_image.mpr ⟨fun _ => false,Finset.mem_univ _,by funext i; simp [cut]⟩
    have he (x : Word L) : rawPauli [] (input L) x = ‖input L x‖^2 := by
      change (∑ _e : Unit, ‖(1:ℂ)‖^2 * ‖input L (addMask (fun _ => false) x)‖^2) = _
      have he : addMask (fun _ => false) x = x := by funext i; simp [addMask]
      rw [he]; simp
    simpa [signedSum,meanExpansion,pauliFactors,h0,he,circuit] using h
  | cons g gs ih =>
    rw [pauli_character_step,ih]
    by_cases h : character z g.op.mask=1 <;> simp [pauliFactors,h]


end
end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.TorusTree
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! A physical tree witness for every nonempty proper set of square-torus faces.
Choose a missing face as root. In translated torus coordinates move one step
left until the x coordinate is zero, then move down. Rank decreases at each
step. Removing faces in descending rank constructs an invertible face table. -/
noncomputable section
namespace PeakedCircuits.Torus
open PeakedCircuits.Decoding
open scoped Classical

def faceEmb {L : ℕ} (B : Finset (Site L)) : B ↪ Site L :=
  ⟨Subtype.val,Subtype.val_injective⟩

def rootRank {L : ℕ} (o f : Site L) : ℕ := (f.1 - o.1).val + (f.2 - o.2).val

def rootEdge {L : ℕ} (o f : Site L) : Edge L :=
  if f.1 = o.1 then (true,f) else (false,f)

private theorem pred_val {L : ℕ} [NeZero L] (x : ZMod L) (hx : x ≠ 0) :
    (x-1).val + 1 = x.val := by
  have hp : 0 < x.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr hx)
  have he : (((x.val - 1 : ℕ) : ZMod L)) = x-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ x.val),Nat.cast_one,ZMod.natCast_zmod_val]
  rw [←he,ZMod.val_natCast_of_lt (by have := x.val_lt; omega)]
  omega

theorem rank_dx {L : ℕ} [NeZero L] (o f : Site L) (hx : f.1 ≠ o.1) :
    rootRank o (f - dx L) < rootRank o f := by
  have h := pred_val (f.1-o.1) (sub_ne_zero.mpr hx)
  simp only [rootRank,dx,Prod.fst_sub,Prod.snd_sub,sub_zero]
  have he : f.1 - 1 - o.1 = f.1 - o.1 - 1 := by abel
  rw [he]
  omega

theorem rank_dy {L : ℕ} [NeZero L] (o f : Site L) (hy : f.2 ≠ o.2) :
    rootRank o (f - dy L) < rootRank o f := by
  have h := pred_val (f.2-o.2) (sub_ne_zero.mpr hy)
  simp only [rootRank,dy,Prod.fst_sub,Prod.snd_sub,sub_zero]
  have he : f.2 - 1 - o.2 = f.2 - o.2 - 1 := by abel
  rw [he]
  omega

/-- The chosen physical edge touches its source face and exactly one
neighbor of strictly smaller rank. -/
theorem tree_edge_faces {L : ℕ} [NeZero L] (o f : Site L) (ho : f ≠ o) :
    face (single (rootEdge o f)) f = true ∧
    ∀ g, g ≠ f → face (single (rootEdge o f)) g = true → rootRank o g < rootRank o f := by
  by_cases hx : f.1 = o.1
  · have hy : f.2 ≠ o.2 := fun h => ho (Prod.ext hx h)
    have hr := rank_dy o f hy
    have hd : f ≠ f-dy L := fun h => (ne_of_lt hr) (congrArg (rootRank o) h.symm)
    simp only [rootEdge,hx,if_true,single_face,Bool.true_eq]
    constructor
    · simp [hd]
    · intro g hgf h
      have hg : g = f - dy L := by simpa [hgf] using h
      rwa [hg]
  · have hr := rank_dx o f hx
    have hd : f ≠ f-dx L := fun h => (ne_of_lt hr) (congrArg (rootRank o) h.symm)
    simp only [rootEdge,hx,if_false,single_face,Bool.false_eq_true]
    constructor
    · simp [hd]
    · intro g hgf h
      have hg : g = f - dx L := by simpa [hgf] using h
      rwa [hg]

private theorem no_path_flip {L : ℕ} (gs : List (Gate L)) (f : Site L)
    (h : ∀ g ∈ gs, face g.op.mask f = false) (e : Paths gs.length) :
    face (pathMask gs e) f = false := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hh := ih (fun j hj => h j (by simp [hj])) e.2
    cases hb : e.1 <;> simp [pathMask,hb,face_add,hh,h g (by simp)]

private theorem child_head {L : ℕ} (g : Gate L) (gs : List (Gate L)) (f : Site L)
    (hg : face g.op.mask f = true) (ht : ∀ j ∈ gs, face j.op.mask f = false)
    (e : Paths (g::gs).length) : face (pathMask (g::gs) e) f = e.1 := by
  have h := no_path_flip gs f ht e.2
  cases hb : e.1 <;> simp [pathMask,hb,h,face_add,hg]

private theorem tail_face {L : ℕ} (g : Gate L) (gs : List (Gate L))
    (e : Paths (g::gs).length) (f : Site L) :
    face (pathMask (g::gs) e) f =
      (face (pathMask gs e.2) f ^^ (e.1 && face g.op.mask f)) := by
  cases hb : e.1 <;> simp [pathMask,hb,face_add]

private theorem extend_bijective {L : ℕ} [NeZero L] (s : Finset (Site L)) (a : Site L)
    (ha : a ∈ s) (g : Gate L) (gs : List (Gate L))
    (hb : Function.Bijective (fun e => readFaces (faceEmb (s.erase a)) (pathMask gs e)))
    (hhead : face g.op.mask a = true) (ht : ∀ j ∈ gs, face j.op.mask a = false) :
    Function.Bijective (fun e => readFaces (faceEmb s) (pathMask (g::gs) e)) := by
  let A : s := ⟨a,ha⟩
  have head (e : Paths (g::gs).length) : readFaces (faceEmb s) (pathMask (g::gs) e) A = e.1 :=
    child_head g gs a hhead ht e
  constructor
  · intro e d he
    have hh : e.1 = d.1 := (head e).symm.trans ((congrFun he A).trans (head d))
    apply Prod.ext hh
    apply hb.1
    funext i
    have hi := congrFun he (⟨i.val, Finset.mem_of_mem_erase i.property⟩ : s)
    change face (pathMask (g::gs) e) i.val = face (pathMask (g::gs) d) i.val at hi
    rw [tail_face,tail_face,hh] at hi
    change face (pathMask gs e.2) i.val = face (pathMask gs d.2) i.val
    simpa using hi
  · intro y
    let z : (s.erase a) → Bool := fun i =>
      y ⟨i.val,Finset.mem_of_mem_erase i.property⟩ ^^ (y A && face g.op.mask i.val)
    obtain ⟨k,hk⟩ := hb.2 z
    let e : Paths (g::gs).length := (y A,k)
    refine ⟨e,?_⟩
    funext i
    by_cases h : i.val = a
    · have hi : i = A := Subtype.ext h
      subst i
      exact head e
    · let j : s.erase a := ⟨i.val,Finset.mem_erase.mpr ⟨h,i.property⟩⟩
      have hj := congrFun hk j
      change face (pathMask gs k) i.val = (y i ^^ (y A && face g.op.mask i.val)) at hj
      change face (pathMask (g::gs) e) i.val = y i
      rw [tail_face]
      change (face (pathMask gs k) i.val ^^ (y A && face g.op.mask i.val)) = y i
      rw [hj]; simp

def treeGate {L : ℕ} (o : Site L) (t : Site L → ℝ) (f : Site L) : Gate L :=
  ⟨.singleZ (rootEdge o f),t f⟩

def gateSource {L : ℕ} (g : Gate L) : Site L :=
  match g.op with
  | .singleZ e => e.2
  | .doubleZ e _ => e.2

@[simp] theorem tree_source {L : ℕ} (o f : Site L) (t : Site L → ℝ) :
    gateSource (treeGate o t f) = f := by
  simp only [gateSource,treeGate,rootEdge]; split <;> rfl

/-- Existence of a physical fault list whose measured path table is invertible,
for *every* proper subset of the faces. -/
theorem realize_face_tree {L : ℕ} [NeZero L] (o : Site L) (t : Site L → ℝ)
    (s : Finset (Site L)) (ho : o ∉ s) :
    ∃ gs : List (Gate L), gs.length = s.card ∧
      (∀ j ∈ gs, ∃ f ∈ s, j = treeGate o t f) ∧ (gs.map gateSource).Nodup ∧
      Function.Bijective (fun e => readFaces (faceEmb s) (pathMask gs e)) := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨a,ha,hmax⟩ := s.exists_max_image (rootRank o) h
      obtain ⟨gs,hlen,hg,hnd,hb⟩ := ih (s.erase a) (Finset.erase_ssubset ha)
        (fun h' => ho (Finset.mem_of_mem_erase h'))
      have hhead := (tree_edge_faces o a (fun h' => ho (h' ▸ ha))).1
      have htail (j) (hj : j ∈ gs) : face (Gate.op j).mask a = false := by
        obtain ⟨f,hf,rfl⟩ := hg j hj
        obtain ⟨hfa,hfs⟩ := Finset.mem_erase.mp hf
        apply Bool.eq_false_iff.mpr
        intro hflip
        exact (Nat.not_lt_of_ge (hmax f hfs)) ((tree_edge_faces o f (fun h' => ho (h' ▸ hfs))).2 a hfa.symm hflip)
      refine ⟨treeGate o t a :: gs,?_,?_,?_,extend_bijective s a ha _ gs hb hhead htail⟩
      · simp [hlen,Finset.card_erase_add_one ha]
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact ⟨_,ha,rfl⟩
        · obtain ⟨f,hf,rfl⟩ := hg j hj
          exact ⟨_,Finset.mem_of_mem_erase hf,rfl⟩
      · simp only [List.map_cons,tree_source,List.nodup_cons]
        refine ⟨?_,hnd⟩
        intro hh
        obtain ⟨j,hj,he⟩ := List.mem_map.mp hh
        obtain ⟨f,hf,rfl⟩ := hg j hj
        rw [tree_source] at he
        exact (Finset.mem_erase.mp hf).1 he
    · have hem := Finset.not_nonempty_iff_eq_empty.mp h
      subst s
      refine ⟨[],by simp,by simp,by simp,?_,?_⟩
      · intro e d _; exact @Subsingleton.elim Unit _ e d
      · intro y; refine ⟨(),?_⟩
        funext i; exact False.elim (Finset.notMem_empty _ i.property)

theorem horizontal_flips_source {L : ℕ} [Fact (1 < L)] (f : Site L) :
    face (horizontal f).mask f = true := by
  have hx : dx L ≠ 0 := by
    intro h; have hh := congrArg Prod.fst h
    exact (one_ne_zero : (1 : ZMod L) ≠ 0) hh
  have hy : dy L ≠ 0 := by
    intro h; have hh := congrArg Prod.snd h
    exact (one_ne_zero : (1 : ZMod L) ≠ 0) hh
  have hxy : dx L + dy L ≠ 0 := by
    intro h; have hh := congrArg Prod.fst h
    have hz : (1 : ZMod L) + 0 = 0 := hh
    exact (one_ne_zero : (1 : ZMod L) ≠ 0) (by simpa using hz)
  change face (addMask (single (true,f)) (single (true,f-dx L))) f = true
  simp [face_add,single_face,eq_sub_iff_add_eq,add_assoc,add_comm,add_left_comm,hx,hy,hxy]

/-- Full geometric witness for Appendix G: any nonempty proper block on the square
torus admits one rotation per tree edge and two physical vertex-pair rotations for
which the determinant has the claimed size for *every* complementary pair. -/
theorem exists_tagged_square_torus_witness {L : ℕ} [NeZero L] [Fact (1 < L)] (s : Finset (Site L))
    (h : s.Nonempty) (o : Site L) (ho : o ∉ s) :
    ∃ (a : Site L) (gs : List (Gate L)), a ∈ s ∧ gs.length = s.card ∧ (gs.map gateSource).Nodup ∧
    (∀ j ∈ gs, j.op = .singleZ (rootEdge o (gateSource j))) ∧
    ∀ y : s → Bool,
    let ψ := circuit gs (input L)
    let P := fun z => cellMass (faceEmb s) z
      (rotate (quarter (horizontal a)) (rotate (quarter (vertical a)) ψ))
    let Q := fun z => lawCell (faceEmb s) z (pauliPost a (rawPauli gs (input L)))
    |P y * Q (complement y) - P (complement y) * Q y| = ((1/2 : ℝ)^s.card)^2 := by
  obtain ⟨a,ha,hmax⟩ := s.exists_max_image (rootRank o) h
  let t := fun _ : Site L => Real.pi/4
  obtain ⟨gs,hlen,hg,hnd,hb⟩ := realize_face_tree o t (s.erase a)
    (fun hh => ho (Finset.mem_of_mem_erase hh))
  let g : Gate L := ⟨.singleZ (rootEdge o a),Real.pi/6⟩
  have hhead : face g.op.mask a = true := (tree_edge_faces o a (fun h' => ho (h' ▸ ha))).1
  have htail (j) (hj : j ∈ gs) : face (Gate.op j).mask a = false := by
    obtain ⟨f,hf,rfl⟩ := hg j hj
    obtain ⟨hfa,hfs⟩ := Finset.mem_erase.mp hf
    apply Bool.eq_false_iff.mpr
    intro hf
    exact (Nat.not_lt_of_ge (hmax f hfs)) ((tree_edge_faces o f (fun h' => ho (h' ▸ hfs))).2 a hfa.symm hf)
  have hsize : gs.length + 1 = s.card := hlen ▸ Finset.card_erase_add_one ha
  have hsrc : gateSource g = a := (tree_source o a (fun _ => Real.pi/6))
  have nd : ((g::gs).map gateSource).Nodup := by
    simp only [List.map_cons,hsrc,List.nodup_cons]
    refine ⟨?_,hnd⟩
    intro hh
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hh
    obtain ⟨f,hf,rfl⟩ := hg j hj
    exact (Finset.mem_erase.mp hf).1 (by simpa using he)
  refine ⟨a,g::gs,ha,hsize,nd,?_,?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · rw [hsrc]
    · obtain ⟨f,_,rfl⟩ := hg j hj
      rw [tree_source]; rfl
  intro y
  rw [←hsize]
  apply physical_witness_determinant (faceEmb s) g gs rfl _ (⟨a,ha⟩ : s)
    (extend_bijective s a ha g gs hb hhead htail) (child_head g gs a hhead htail) a _ y
  · intro j hj
    obtain ⟨f,_,rfl⟩ := hg j hj
    rfl
  · exact horizontal_flips_source a

/-- Full geometric witness for Appendix G: any nonempty proper block on the square
torus admits one rotation per tree edge and two physical vertex-pair rotations for
which the determinant has the claimed size for *every* complementary pair. -/
theorem exists_square_torus_witness {L : ℕ} [NeZero L] [Fact (1 < L)] (s : Finset (Site L))
    (h : s.Nonempty) (o : Site L) (ho : o ∉ s) :
    ∃ (a : Site L) (gs : List (Gate L)), a ∈ s ∧ gs.length = s.card ∧
    ∀ y : s → Bool,
    let ψ := circuit gs (input L)
    let P := fun z => cellMass (faceEmb s) z
      (rotate (quarter (horizontal a)) (rotate (quarter (vertical a)) ψ))
    let Q := fun z => lawCell (faceEmb s) z (pauliPost a (rawPauli gs (input L)))
    |P y * Q (complement y) - P (complement y) * Q y| = ((1/2 : ℝ)^s.card)^2 := by
  obtain ⟨a,gs,ha,hlen,_,_,he⟩ := exists_tagged_square_torus_witness s h o ho
  exact ⟨a,gs,ha,hlen,he⟩

/-- All compiled angles in the witness can be programmed by original
controlled phases and compensated one-edge rotation angles. -/
theorem compiled_angle_recovery {ι : Type*} (N : Finset ι) (β : ℝ) (γ : ι → ℝ) :
    let θ := fun i => 4 * γ i
    let α := β + ∑ i ∈ N, γ i
    α - (∑ i ∈ N, θ i) / 4 = β ∧ ∀ i, θ i / 4 = γ i := by
  dsimp only
  rw [←Finset.mul_sum]
  constructor
  · ring
  · intro i; ring

end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.TorusMeanGeometry
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! The two distinct second-order interference terms at a degree-two vertex. -/
noncomputable section
namespace PeakedCircuits.Torus
open Decoding


theorem character_single {L : ℕ} [NeZero L] (z : Word L) (e : Edge L) :
    character z (single e) = if z e then -1 else 1 := by
  unfold character
  rw [Finset.prod_eq_single e]
  · cases h : z e <;> simp [single,binarySign,h]
  · intro j _ hj; simp [binarySign,single,hj]
  · simp

private def matching (j : Fin 3) : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) :=
  ![((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))] j

def pairedSlots (j : Fin 3) : Fin 8 × Fin 8 := ![(2,7),(3,6),(4,5)] j

private theorem pairs_realized {L : ℕ} (a : Site L) (j : Fin 3) :
    slotFault a (pairedSlots j).1 = .doubleZ (spoke a (matching j).1.1) (spoke a (matching j).1.2) ∧
    slotFault a (pairedSlots j).2 = .doubleZ (spoke a (matching j).2.1) (spoke a (matching j).2.2) := by
  fin_cases j <;> exact ⟨rfl,rfl⟩

theorem paired_slots_distinct : Function.Injective pairedSlots := by decide

theorem paired_masks_cut {L : ℕ} (a : Site L) (j : Fin 3) :
    addMask (slotFault a (pairedSlots j).1).mask (slotFault a (pairedSlots j).2).mask =
      cut (fun v => decide (v=a)) := by
  rw [←opposite_pairs_form_cut a,(pairs_realized a j).1,(pairs_realized a j).2]
  funext q; fin_cases j <;>
    simp [matching,Fault.mask,horizontal,vertical,addMask,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

private def crosses (z : Fin 4 → Bool) (j : Fin 3) : Prop :=
  z (matching j).1.1 ≠ z (matching j).1.2 ∧ z (matching j).2.1 ≠ z (matching j).2.2

private instance (z : Fin 4 → Bool) (j : Fin 3) : Decidable (crosses z j) := by
  unfold crosses;infer_instance

private theorem two_crossings : ∀ z : Fin 4 → Bool, weight z = 2 →
    ∃ i j : Fin 3, i ≠ j ∧ crosses z i ∧ crosses z j := by
  decide +revert

private theorem cross_pair_sign {L : ℕ} [NeZero L] (z : Word L) (e f : Edge L)
    (h : z e ≠ z f) : character z (Fault.doubleZ e f).mask = -1 := by
  rw [Fault.mask,character_add,character_single,character_single]
  cases he : z e <;> cases hf : z f <;> simp_all

/-- At any vertex with exactly two edges of the X check, two distinct matchings of the
four incident edge qubits consist of active ZZ gates. The masks of each such pair
multiply to the vertex cut. -/
theorem two_active_pair_relations {L : ℕ} [NeZero L] (z : Word L) (a : Site L)
    (hdeg : weight (fun i : Fin 4 => z (spoke a i)) = 2) :
    ∃ i j : Fin 3, i ≠ j ∧ ∀ k ∈ [i,j],
      character z (slotFault a (pairedSlots k).1).mask = -1 ∧
      character z (slotFault a (pairedSlots k).2).mask = -1 ∧
      addMask (slotFault a (pairedSlots k).1).mask (slotFault a (pairedSlots k).2).mask =
        cut (fun v => decide (v=a)) := by
  obtain ⟨i,j,hij,hi,hj⟩ := two_crossings _ hdeg
  refine ⟨i,j,hij,?_⟩
  intro k hk
  have hc : crosses (fun p => z (spoke a p)) k := by simpa using (show _ from
    (List.mem_cons.mp hk).elim (fun e => e ▸ hi) (fun e => (List.mem_singleton.mp e) ▸ hj))
  refine ⟨?_,?_,paired_masks_cut a k⟩
  · rw [(pairs_realized a k).1];exact cross_pair_sign z _ _ hc.1
  · rw [(pairs_realized a k).2];exact cross_pair_sign z _ _ hc.2

private theorem local_uniform : ∀ h : Fin 4 → Bool,
    ((if h 0 then -1 else 1)*(if h 2 then -1 else 1))*
      ((if h 1 then -1 else 1)*(if h 3 then -1 else (1:ℤ))) = 1 →
    weight h ≠ 2 → ∀ i, h i = h 0 := by decide

/-- Every cycle with both an occupied edge and an unoccupied edge
has a degree-two vertex. This includes every nonzero bounded-weight check
when its weight bound is smaller than the total number of edges. -/
theorem cycle_has_degree_two {L : ℕ} [NeZero L] (z : Word L) (hz : z∈cycles L)
    (on off : Edge L) (hon : z on=true) (hoff : z off=false) :
    ∃ a, weight (fun i : Fin 4 => z (spoke a i)) = 2 := by
  by_contra! hdeg
  have constV (a : Site L) (i : Fin 4) : z (spoke a i) = z (spoke a 0) := by
    apply local_uniform _ _ (hdeg a)
    have hcut := (Finset.mem_filter.mp hz).2 (fun v => decide (v=a))
    rw [←opposite_pairs_form_cut a,character_add] at hcut
    simp only [horizontal,vertical,Fault.mask,character_add,character_single] at hcut
    exact_mod_cast hcut
  let o := off.2
  let f := fun v : Site L => z (spoke v 0)
  have hh (v : Site L) : f v = f o := by
    induction v using (measure (rootRank o)).wf.induction with
    | h v ih =>
      by_cases h : v=o
      · exact congrArg f h
      by_cases hx : v.1 = o.1
      · have hy : v.2 ≠ o.2 := fun h' => h (Prod.ext hx h')
        have low := ih (v-dy L) (rank_dy o v hy)
        exact (constV v 3).symm.trans ((constV (v-dy L) 1).trans low)
      · exact (constV v 2).symm.trans (ih (v-dx L) (rank_dx o v hx))
  have edgeConst (e : Edge L) : z e = f o := by
    obtain ⟨d,v⟩ := e
    cases d
    · exact (constV v 1).trans (hh v)
    · exact hh v
  have he := (edgeConst on).trans (edgeConst off).symm
  simp [hon,hoff] at he

end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.TorusCutDistance
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! Every nonempty star product on an L×L square torus, L≥2, has weight at least four. -/
noncomputable section
namespace PeakedCircuits.Torus
open Decoding
open scoped Classical

/-- A binary coloring that changes on a cyclic line must change again. -/
private theorem second_change {L : ℕ} [NeZero L] (color : ZMod L → Bool) (a : ZMod L)
    (h : color a ≠ color (a+1)) : ∃ j, j ≠ a ∧ color j ≠ color (j+1) := by
  by_contra! hn
  let b := fun i => if color i then (1:ℤ) else 0
  have he : (∑ i, b i) = ∑ i, b (i+1) := (Equiv.sum_comp (Equiv.addRight (1:ZMod L)) b).symm
  rw [←sub_eq_zero,←Finset.sum_sub_distrib,Finset.sum_eq_single a] at he
  · change (if color a then 1 else 0) - (if color (a+1) then 1 else 0) = (0:ℤ) at he
    cases h1 : color a <;> cases h2 : color (a+1) <;> simp_all
  · intro j _ hj; dsimp [b];rw [hn j hj];simp
  · simp

private def step (L : ℕ) (d : Bool) := if d then dx L else dy L
private def ortho {L : ℕ} (d : Bool) (u : Site L) := if d then u.2 else u.1

private def lineEdges {L : ℕ} [NeZero L] (A : Site L → Bool) (d : Bool) (u : Site L) : Finset (Edge L) :=
  Finset.univ.filter (fun e => cut A e = true ∧ e.1=d ∧ ortho d e.2 = ortho d u)

private theorem line_two {L : ℕ} [NeZero L] (A : Site L → Bool) (d : Bool) (u : Site L)
    (h : cut A (d,u) = true) : 2 ≤ (lineEdges A d u).card := by
  let v (t : ZMod L) : Site L := if d then (t,u.2) else (u.1,t)
  let a := if d then u.1 else u.2
  have hv : v a = u := by cases d <;> simp [v,a]
  have hstep (t : ZMod L) : v t + step L d = v (t+1) := by
    cases d <;> simp [step,v,dx,dy,Prod.mk_add_mk]
  have hot (t : ZMod L) : cut A (d,v t) = (A (v t) ^^ A (v (t+1))) := by
    change (A (v t) ^^ A (v t + step L d)) = _;rw [hstep]
  have ha : A (v a) ≠ A (v (a+1)) := by
    intro he
    rw [←hv,hot,he] at h; simp at h
  obtain ⟨j,hja,hj⟩ := second_change (fun t => A (v t)) a ha
  have hhot : cut A (d,v j) = true := by
    rw [hot];cases h1 : A (v j) <;> cases h2 : A (v (j+1)) <;> simp_all
  have hdiff : (d,v j) ≠ (d,u) := by
    intro h
    have hh := congrArg Prod.snd h
    cases d
    · exact hja (congrArg Prod.snd hh)
    · exact hja (congrArg Prod.fst hh)
  have sub : {(d,v j),(d,u)} ⊆ lineEdges A d u := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl|he
    · cases d <;> simp_all [lineEdges,v,ortho]
    · replace he := Finset.mem_singleton.mp he
      subst e; simp [lineEdges,h]
  simpa [hdiff] using Finset.card_le_card sub

private theorem four_from_lines {L : ℕ} [NeZero L] (A : Site L → Bool) (d d' : Bool) (u u' : Site L)
    (h : cut A (d,u) = true) (h' : cut A (d',u') = true)
    (sep : d≠d' ∨ ortho d u ≠ ortho d u') : 4 ≤ weight (cut A) := by
  let s := lineEdges A d u; let t := lineEdges A d' u'
  have disj : Disjoint s t := by
    refine Finset.disjoint_left.mpr ?_
    intro e hs ht
    have hh := (Finset.mem_filter.mp hs).2
    have hh' := (Finset.mem_filter.mp ht).2
    have ed := hh.2.1.symm.trans hh'.2.1
    rcases sep with h|h
    · exact h ed
    · subst d';exact h (hh.2.2.symm.trans hh'.2.2)
  have sub : s ∪ t ⊆ Finset.univ.filter (fun e => cut A e=true) := by
    intro e he
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp he with h|h <;> exact (Finset.mem_filter.mp h).2.1
  have hh := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj] at hh
  have h1 : 2 ≤ s.card := line_two _ _ _ h
  have h2 : 2 ≤ t.card := line_two _ _ _ h'
  have he : weight (cut A) = (Finset.univ.filter (fun e => cut A e=true)).card := by simp [weight]
  rw [he]; omega

theorem nonzero_cut_weight {L : ℕ} [NeZero L] [Fact (1 < L)] (A : Site L → Bool)
    (e : Edge L) (h : cut A e = true) : 4 ≤ weight (cut A) := by
  obtain ⟨d,u⟩ := e
  let v := u + step L (!d)
  by_cases hv : cut A (d,v)=true
  · apply four_from_lines A d d u v h hv (Or.inr ?_)
    cases d <;> simp [ortho,v,step,dy,dx,Ne.symm (one_ne_zero : (1:ZMod L) ≠ 0)]
  · have oth : cut A (!d,u)=true ∨ cut A (!d,u+step L d)=true := by
      change (A u ^^ A (u+step L d)) = true at h
      change ¬ (A v ^^ A (v+step L d)) = true at hv
      have hcomm : (u+step L d)+step L (!d) = v+step L d := by dsimp [v];abel
      change (A u ^^ A v)=true ∨ (A (u+step L d) ^^ A ((u+step L d)+step L (!d)))=true
      rw [hcomm]
      cases h0 : A u <;> cases h1 : A (u+step L d) <;> cases h2 : A v <;> cases h3 : A (v+step L d) <;> simp_all
    have hd : d ≠ !d := by cases d <;> decide
    exact oth.elim (fun x => four_from_lines A d (!d) u u h x (Or.inl hd))
      (fun x => four_from_lines A d (!d) u _ h x (Or.inl hd))

end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.TorusMeanExpansion
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! Character-average representation and a uniform fourth-order lower
remainder for coherent parity means. -/
noncomputable section
namespace PeakedCircuits.Torus
open Decoding
open scoped Classical

theorem zero_cut (L : ℕ) [NeZero L] : (fun _ : Edge L => false) ∈ cuts L := by
  exact Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _,by funext e;simp [cut]⟩

theorem cycles_nonempty (L : ℕ) [NeZero L] : (cycles L).Nonempty := by
  refine ⟨fun _ => false,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  intro a;simp [character,binarySign]

def cycleMean {L : ℕ} [NeZero L] (f : Word L → ℝ) := (∑ x ∈ cycles L, f x) / (cycles L).card

theorem cycleMean_char {L : ℕ} [NeZero L] (d : Word L) :
    cycleMean (fun x => character x d) = if d∈cuts L then 1 else 0 := by
  let scale := (Real.sqrt ((2:ℝ)^Fintype.card (Edge L)))⁻¹*(Real.sqrt ((cycles L).card:ℝ))⁻¹
  have hC : 0 < ((cycles L).card:ℝ) := by exact_mod_cast (cycles_nonempty L).card_pos
  have hs : 0 < scale := by dsimp [scale];positivity
  have hh (v : Word L) : scale*(∑ x ∈ cycles L, character x v) = uniformAmp (cuts L) v := by
    have he := cycle_state_x_readout v
    have hc : input L v = (uniformAmp (cuts L) v:ℝ) := by by_cases h : v∈cuts L <;> simp [input,uniformAmp,h]
    rw [hc,Complex.ofReal_inj] at he
    rw [←he]
    unfold hadamard Fourier.transform
    simp only [uniformAmp,ite_mul,zero_mul,←Finset.sum_filter]
    rw [show Finset.univ.filter (fun x => x∈cycles L) = cycles L by ext;simp]
    rw [mul_assoc,Finset.mul_sum];congr 1
    apply Finset.sum_congr rfl;intro x _;rw [character_comm]
  have hz := hh (fun _ => false)
  simp [character,binarySign,uniformAmp,zero_cut] at hz
  have hd := hh d
  unfold cycleMean
  by_cases hg : d∈cuts L
  · rw [if_pos hg,div_eq_one_iff_eq hC.ne']
    apply mul_left_cancel₀ hs.ne';simpa [uniformAmp,hg,hz] using hd
  · rw [if_neg hg];simp [uniformAmp,hg,hs.ne'] at hd; simp [hd]

private def cmean {L : ℕ} [NeZero L] (f : Word L → ℂ) : ℂ :=
  (∑ x ∈ cycles L, f x) / ((cycles L).card:ℂ)

private theorem cmean_linear {L : ℕ} [NeZero L] (a b : ℂ) (f g : Word L → ℂ) :
    cmean (fun x => a*f x+b*g x) = a*cmean f+b*cmean g := by
  simp [cmean,Finset.sum_add_distrib,←Finset.mul_sum];ring

private theorem cmean_char {L : ℕ} [NeZero L] (d : Word L) :
    cmean (fun x => (character x d:ℂ)) = if d∈cuts L then 1 else 0 := by
  have h := congrArg (fun r : ℝ => (r:ℂ)) (cycleMean_char d)
  unfold cycleMean cmean at *
  push_cast at h; split <;> simp_all

def activeAngles {L : ℕ} [NeZero L] (z : Word L) (gs : List (Gate L)) :=
  gs.filter (fun g => decide (character z g.op.mask ≠ 1))

def phasedTerm {L : ℕ} [NeZero L] (x : Word L) (g : Gate L) : ℝ := (2*g.angle)*character x g.op.mask
def phaseSum {L : ℕ} [NeZero L] (x : Word L) (gs : List (Gate L)) : ℝ :=
  (gs.map (phasedTerm x)).sum

private theorem euler_sign (t a : ℝ) (ha : a^2=1) :
    Complex.exp (Complex.I*(t*a:ℝ)) = (Real.cos t:ℂ)+Complex.I*(Real.sin t:ℂ)*(a:ℂ) := by
  rw [mul_comm Complex.I,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  rcases sq_eq_one_iff.mp ha with rfl|rfl <;> simp <;> ring

private theorem phase_rec {L : ℕ} [NeZero L] (z : Word L) (gs : List (Gate L)) (d : Word L) :
    meanExpansion z (fun k => if k∈cuts L then 1 else 0) gs d =
    cmean (fun x => (character x d:ℂ)*Complex.exp (Complex.I*(phaseSum x (activeAngles z gs):ℝ))) := by
  induction gs generalizing d with
  | nil => simpa [meanExpansion,phaseSum,activeAngles] using (cmean_char d).symm
  | cons g gs ih =>
    by_cases h : character z g.op.mask=1
    · simpa [meanExpansion,h,activeAngles] using ih d
    simp only [meanExpansion,h,if_false,ih,activeAngles,List.filter_cons,not_false_eq_true,
      decide_eq_true_eq,h,if_true,phaseSum,List.map_cons,List.sum_cons]
    rw [←cmean_linear]
    congr 1;funext x
    simp only [if_pos h,List.map_cons,List.sum_cons,Complex.ofReal_add,mul_add,Complex.exp_add,phasedTerm,character_add]
    rw [Complex.ofReal_mul (character x d)]
    rw [euler_sign (2*g.angle) _ (char_squares x g.op.mask)]
    ring

theorem coherent_mean_as_cosine {L : ℕ} [NeZero L] (z : Word L) (gs : List (Gate L)) (hz : z∈cycles L) :
    (∑ x, character z x * ‖circuit gs (input L) x‖^2) =
      cycleMean (fun x => Real.cos (phaseSum x (activeAngles z gs))) := by
  have ho : ∀ x : Word L, character x (fun _ => false) = 1 := fun x => by simp [character,binarySign]
  have he := (physical_parity_mean z gs hz).trans (phase_rec z gs (fun _ => false))
  simp only [ho,Complex.ofReal_one,one_mul] at he
  have h := congrArg Complex.re he
  unfold cmean at h
  rw [div_eq_mul_inv, mul_comm _ (_⁻¹)] at h
  have hc : (((cycles L).card:ℂ)⁻¹) = ((((cycles L).card:ℝ)⁻¹:ℝ):ℂ) := by simp
  rw [hc] at h
  simp only [Complex.re_sum,←Complex.ofReal_mul,←Complex.ofReal_pow,Complex.ofReal_re,
    Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm Complex.I,Complex.exp_ofReal_mul_I_re] at h
  simpa [cycleMean,div_eq_mul_inv,mul_comm] using h


private theorem cycleMean_const {L : ℕ} [NeZero L] (k : ℝ) :
    cycleMean (fun _ : Word L => k) = k := by
  have h : ((cycles L).card:ℝ) ≠ 0 := by exact_mod_cast (cycles_nonempty L).card_pos.ne'
  simp [cycleMean,h]

private theorem cycleMean_linear {L : ℕ} [NeZero L] (a b : ℝ) (f g : Word L → ℝ) :
    cycleMean (fun x => a*f x+b*g x) = a*cycleMean f+b*cycleMean g := by
  simp [cycleMean,Finset.sum_add_distrib,←Finset.mul_sum];ring

private theorem cycleMean_mono {L : ℕ} [NeZero L] {f g : Word L → ℝ}
    (h : ∀ x∈cycles L, f x ≤ g x) : cycleMean f ≤ cycleMean g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

private theorem cos_upper_fourth {x : ℝ} (hx : |x| ≤ 1) :
    Real.cos x ≤ 1-x^2/2+x^4 := by
  let y := |x|/2
  have hy : 0 ≤ y := by dsimp [y];positivity
  have hy' : y ≤ 1/2 := by dsimp [y];linarith
  have hc : Real.cos x = 1-2*Real.sin y^2 := by
    rw [←Real.cos_abs,show |x| = 2*y by dsimp [y];ring,Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq y]
  have hs : y-y^3/4 ≤ Real.sin y := by
    rcases eq_or_lt_of_le hy with hz|hh
    · simp [←hz]
    · nlinarith [Real.sin_gt_sub_cube hh, show 0 ≤ y^3 by positivity]
  have y2 : y^2 ≤ 1 := by nlinarith [sq_nonneg (1/2-y),mul_nonneg hy (show 0≤1-y by linarith)]
  have hnon : 0 ≤ y-y^3/4 := by nlinarith [mul_nonneg hy (sub_nonneg.mpr y2)]
  have hsq := mul_self_le_mul_self hnon hs
  have hx2 : x^2=(2*y)^2 := by dsimp [y]; rw [show 2*(|x|/2)=|x| by ring,sq_abs]
  have hx4 : x^4=((2*y)^2)^2 := by rw [←hx2];ring
  rw [hc,hx4,hx2]
  nlinarith [sq_nonneg (y^3),sq_nonneg (y^2)]

def angleMass {L : ℕ} (gs : List (Gate L)) := (gs.map fun g => |2*g.angle|).sum
def sqMass {L : ℕ} (gs : List (Gate L)) := (gs.map fun g => (2*g.angle)^2).sum

private theorem angleMass_nonneg {L : ℕ} (gs : List (Gate L)) : 0 ≤ angleMass gs := by
  induction gs with
  | nil => simp [angleMass]
  | cons g gs ih => exact add_nonneg (abs_nonneg _) ih

private theorem phase_le_mass {L : ℕ} [NeZero L] (x : Word L) (gs : List (Gate L)) :
    |phaseSum x gs| ≤ angleMass gs := by
  induction gs with
  | nil => simp [phaseSum,angleMass]
  | cons g gs ih =>
    have hx : |phasedTerm x g| = |2*g.angle| := by
      rcases sq_eq_one_iff.mp (char_squares x g.op.mask) with hi|hi <;> simp [phasedTerm,hi]
    exact (abs_add_le _ _).trans (add_le_add hx.le ih)

private theorem cosprod_lower {L : ℕ} (gs : List (Gate L)) (h : angleMass gs ≤ 1) :
    1-sqMass gs/2 ≤ (gs.map fun g => Real.cos (2*g.angle)).prod := by
  induction gs with
  | nil => simp [sqMass]
  | cons g gs ih =>
    change |2*g.angle|+angleMass gs ≤ 1 at h
    have hx := angleMass_nonneg gs
    have ha : |2*g.angle| ≤ 1 := by linarith
    have hb := Real.one_sub_sq_div_two_le_cos (x:=2*g.angle)
    have hpos : 0 ≤ Real.cos (2*g.angle) := by
      have hs := sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2
      nlinarith
    have hmass : 0 ≤ sqMass gs := by
      apply List.sum_nonneg; intro a ha;obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha;positivity
    have ht := ih (by linarith [abs_nonneg (2*g.angle)])
    change 1-((2*g.angle)^2+sqMass gs)/2 ≤ Real.cos (2*g.angle)*(gs.map fun u => Real.cos (2*u.angle)).prod
    nlinarith [mul_le_mul_of_nonneg_left ht hpos,
      mul_nonneg (sub_nonneg.mpr (Real.cos_le_one (2*g.angle))) hmass]

private theorem pauli_prod_active {L : ℕ} [NeZero L] (z : Word L) (gs : List (Gate L)) :
    pauliFactors z gs = ((activeAngles z gs).map fun g => Real.cos (2*g.angle)).prod := by
  induction gs with
  | nil => rfl
  | cons g gs ih => by_cases h : character z g.op.mask=1 <;> simp [pauliFactors,activeAngles,h] at * <;> tauto

theorem physical_quadratic_gap {L : ℕ} [NeZero L] (z : Word L) (gs : List (Gate L))
    (hz : z∈cycles L) (h : angleMass (activeAngles z gs) ≤ 1) :
    (cycleMean (fun x => (phaseSum x (activeAngles z gs))^2) - sqMass (activeAngles z gs))/2 -
      (angleMass (activeAngles z gs))^4 ≤
      pauliFactors z gs - ∑ x, character z x * ‖circuit gs (input L) x‖^2 := by
  let t := activeAngles z gs
  rw [coherent_mean_as_cosine _ _ hz,pauli_prod_active]
  have hp := cosprod_lower t h
  have hm : cycleMean (fun x => Real.cos (phaseSum x t)) ≤
      cycleMean (fun x => (-(1/2:ℝ)) * (phaseSum x t)^2 + 1*(1+(angleMass t)^4)) := by
    apply cycleMean_mono
    intro x _
    have ha := phase_le_mass x t
    have hb := cos_upper_fourth (ha.trans h)
    have hc := pow_le_pow_left₀ (abs_nonneg _) ha 4
    rw [show |phaseSum x t|^4 = (phaseSum x t)^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]] at hc
    linarith
  rw [cycleMean_linear,cycleMean_const] at hm
  change (_-sqMass t)/2-angleMass t^4 ≤ _-cycleMean (fun x => Real.cos (phaseSum x t))
  linarith


def pairTerm {L : ℕ} [NeZero L] (g h : Gate L) : ℝ :=
  if addMask g.op.mask h.op.mask ∈ cuts L then (2*g.angle)*(2*h.angle) else 0
def crossMass {L : ℕ} [NeZero L] : List (Gate L) → ℝ
  | [] => 0
  | g::gs => (gs.map (pairTerm g)).sum + crossMass gs

private theorem cmean_pair {L : ℕ} [NeZero L] (g h : Gate L) :
    cycleMean (fun x => phasedTerm x g*phasedTerm x h) = pairTerm g h := by
  have he : (fun x => phasedTerm x g*phasedTerm x h) = (fun x =>
      (2*g.angle*(2*h.angle))*character x (addMask g.op.mask h.op.mask)+0*0) := by
    funext x;rw [character_add];simp [phasedTerm];ring
  rw [he,cycleMean_linear,cycleMean_char]
  simp only [zero_mul,add_zero,pairTerm]; split <;> simp

private theorem cmean_phase_mul {L : ℕ} [NeZero L] (g : Gate L) (gs : List (Gate L)) :
    cycleMean (fun x => phasedTerm x g*phaseSum x gs) = (gs.map (pairTerm g)).sum := by
  induction gs with
  | nil => simp [phaseSum,cycleMean]
  | cons h gs ih =>
    have he : (fun x => phasedTerm x g*phaseSum x (h::gs)) = (fun x =>
        1*(phasedTerm x g*phasedTerm x h)+1*(phasedTerm x g*phaseSum x gs)) := by
      funext x;simp only [phaseSum,List.map_cons,List.sum_cons];ring
    rw [he,cycleMean_linear,cmean_pair,ih];simp

private theorem cmean_term_sq {L : ℕ} [NeZero L] (g : Gate L) :
    cycleMean (fun x => phasedTerm x g^2) = (2*g.angle)^2 := by
  simp only [phasedTerm,mul_pow,char_squares,mul_one]
  exact cycleMean_const _

theorem quadratic_cross_terms {L : ℕ} [NeZero L] (gs : List (Gate L)) :
    cycleMean (fun x => (phaseSum x gs)^2) = sqMass gs+2*crossMass gs := by
  induction gs with
  | nil => simp [phaseSum,sqMass,crossMass,cycleMean]
  | cons g gs ih =>
    have he : (fun x => phaseSum x (g::gs)^2) = (fun x =>
      1*(phasedTerm x g^2)+1*(2*(phasedTerm x g*phaseSum x gs)+1*phaseSum x gs^2)) := by
      funext x;simp only [phaseSum,List.map_cons,List.sum_cons];ring
    rw [he,cycleMean_linear,cmean_term_sq,cycleMean_linear,cmean_phase_mul,ih]
    simp [sqMass,crossMass];ring

theorem physical_cut_pair_gap {L : ℕ} [NeZero L] (z : Word L) (gs : List (Gate L))
    (hz : z∈cycles L) (h : angleMass (activeAngles z gs) ≤ 1) :
    crossMass (activeAngles z gs)-(angleMass (activeAngles z gs))^4 ≤
      pauliFactors z gs - ∑ x, character z x * ‖circuit gs (input L) x‖^2 := by
  have hr := physical_quadratic_gap z gs hz h
  rw [quadratic_cross_terms] at hr; linarith

end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.TorusMeanBound
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! Sign of the quadratic interference terms for the torus rotation schedule. -/
noncomputable section
namespace PeakedCircuits.Torus
open Decoding
open scoped Classical

private theorem single_weight {L : ℕ} [NeZero L] (a : Edge L) : weight (single a)=1 := by
  classical
  simp [weight,single]

private theorem short_nonzero_not_cut {L : ℕ} [NeZero L] [Fact (1<L)] {d : Word L}
    (hs : weight d<4) (hn : ∃q,d q=true) : d∉cuts L := by
  intro hc
  obtain ⟨q,hq⟩ := hn
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hc
  have he := nonzero_cut_weight a q hq
  omega

private theorem two_single_no_cut {L : ℕ} [NeZero L] [Fact (1<L)] {a b : Edge L}
    (h : a≠b) : addMask (single a) (single b) ∉cuts L := by
  apply short_nonzero_not_cut
  · have hb := weight_addMask (single a) (single b)
    rw [single_weight,single_weight] at hb;omega
  · exact ⟨a,by simp [single,addMask,h]⟩

private theorem single_double_no_cut {L : ℕ} [NeZero L] [Fact (1<L)] (a b c : Edge L) :
    addMask (single a) (addMask (single b) (single c)) ∉ cuts L := by
  apply short_nonzero_not_cut
  · have hb := weight_addMask (single b) (single c)
    have ha := weight_addMask (single a) (addMask (single b) (single c))
    simp only [single_weight] at hb ha;omega
  · by_cases hb : a=b
    · subst b;exact ⟨c,by simp [single,addMask,Bool.xor_left_comm]⟩
    by_cases hc : a=c
    · subst c;exact ⟨b,by simp [single,addMask,Bool.xor_left_comm,Bool.xor_comm,Bool.xor_assoc]⟩
    exact ⟨a,by simp [single,addMask,hb,hc]⟩

theorem nonnegative_cut_pair {L : ℕ} [NeZero L] [Fact (1<L)] (g h : Gate L)
    (distinct : g.op≠h.op) (hg : ∀ a b,g.op = .doubleZ a b → 0≤g.angle)
    (hh : ∀ a b,h.op = .doubleZ a b → 0≤h.angle) : 0 ≤ pairTerm g h := by
  obtain ⟨g,α⟩ := g;obtain ⟨h,β⟩ := h
  cases g with
  | singleZ a =>
    cases h with
    | singleZ b =>
      have he : a≠b := by intro e;subst b;exact distinct rfl
      simp [pairTerm,Fault.mask,two_single_no_cut he]
    | doubleZ b c => simp [pairTerm,Fault.mask,single_double_no_cut]
  | doubleZ a b =>
    cases h with
    | singleZ c =>
      have he : addMask (addMask (single a) (single b)) (single c) =
          addMask (single c) (addMask (single a) (single b)) := by funext q;exact Bool.xor_comm _ _
      simp [pairTerm,Fault.mask,he,single_double_no_cut]
    | doubleZ c d =>
      have ha : 0≤α := hg a b rfl
      have hb : 0≤β := hh c d rfl
      simp only [pairTerm];split <;> positivity

private theorem nonneg_sum {L : ℕ} [NeZero L] {g : Gate L} {gs : List (Gate L)}
    (hn : ∀ h∈gs,0≤pairTerm g h) : 0≤(gs.map (pairTerm g)).sum := by
  apply List.sum_nonneg;intro x hx;obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hx;exact hn h hh

private theorem cross_nonnegative {L : ℕ} [NeZero L] {gs : List (Gate L)}
    (hyp : gs.Pairwise (fun g h => 0 ≤ pairTerm g h)) : 0≤crossMass gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have h := List.pairwise_cons.mp hyp
    exact add_nonneg (nonneg_sum h.1) (ih h.2)

private theorem cross_target {L : ℕ} [NeZero L] (g h a b : Gate L) (gs : List (Gate L))
    (hyp : (g::h::a::b::gs).Pairwise (fun i j => 0≤pairTerm i j)) :
    pairTerm g h + pairTerm a b ≤ crossMass (g::h::a::b::gs) := by
  obtain ⟨hg,hh⟩ := List.pairwise_cons.mp hyp
  obtain ⟨hh,ha⟩ := List.pairwise_cons.mp hh
  obtain ⟨ha,hb⟩ := List.pairwise_cons.mp ha
  obtain ⟨hb,ht⟩ := List.pairwise_cons.mp hb
  have h1 := nonneg_sum (g:=g) (gs:=a::b::gs) (fun j hj => hg j (List.mem_cons_of_mem _ hj))
  have h2 := nonneg_sum hh
  have h3 := nonneg_sum (g:=a) (gs:=gs) (fun j hj => ha j (List.mem_cons_of_mem _ hj))
  have h4 := nonneg_sum hb
  have h5 := cross_nonnegative ht
  change _ ≤ (pairTerm g h + ((a::b::gs).map (pairTerm g)).sum) +
    (((a::b::gs).map (pairTerm h)).sum + ((pairTerm a b + (gs.map (pairTerm a)).sum) +
    ((gs.map (pairTerm b)).sum + crossMass gs)))
  linarith


private theorem prefix_of_subset {A : Type*} (s t : List A) (hs : s.Nodup) (sub : s⊆t) :
    ∃ r : List A, t.Perm (s++r) := by
  classical
  induction s generalizing t with
  | nil => exact ⟨t,List.Perm.refl _⟩
  | cons g s ih =>
    obtain ⟨hg,hs⟩ := List.nodup_cons.mp hs
    have hm : g∈t := sub List.mem_cons_self
    have ps := List.perm_cons_erase hm
    obtain ⟨r,hr⟩ := ih (t.erase g) hs (by
      intro a ha
      rcases List.mem_cons.mp (ps.mem_iff.mp (sub (List.mem_cons_of_mem _ ha))) with he|hd
      · exact (hg (he ▸ ha)).elim
      · exact hd)
    exact ⟨r,ps.trans (hr.cons g)⟩

private theorem cross_perm {L : ℕ} [NeZero L] {g h : List (Gate L)} (he : g.Perm h) :
    crossMass g = crossMass h := by
  have h1 := quadratic_cross_terms g
  have h2 := quadratic_cross_terms h
  have hs : sqMass g = sqMass h := (he.map _).sum_eq
  have hp : ∀ x : Word L,phaseSum x g=phaseSum x h := fun x => (he.map _).sum_eq
  simp_rw [hp] at h1;linarith

private theorem twice_matched_distinct {L : ℕ} [NeZero L] [Fact (1<L)] (a : Site L)
    {i j : Fin 3} (hij : i≠j) :
    [slotFault a (pairedSlots i).1,slotFault a (pairedSlots i).2,
     slotFault a (pairedSlots j).1,slotFault a (pairedSlots j).2].Nodup := by
  have hx : a≠a-dx L := by
    intro e
    have h := congrArg Prod.fst e
    simp [dx,eq_sub_iff_add_eq] at h
  have hy : a≠a-dy L := by
    intro e
    have h := congrArg Prod.snd e
    simp [dy,eq_sub_iff_add_eq] at h
  fin_cases i <;> fin_cases j <;>
    simp_all [pairedSlots,slotFault,spoke,Ne.symm hx,Ne.symm hy]

private theorem paired_is_double {L : ℕ} (a : Site L) (j : Fin 3) :
    (∃ u v, slotFault a (pairedSlots j).1= .doubleZ u v) ∧
    (∃ u v, slotFault a (pairedSlots j).2= .doubleZ u v) := by
  fin_cases j <;> exact ⟨⟨_,_,rfl⟩,⟨_,_,rfl⟩⟩

theorem torus_fourth_order_meantest {L : ℕ} [NeZero L] [Fact (1<L)]
    (z : Word L) (hz : z ∈ cycles L) (on off : Edge L) (hon : z on=true) (hoff : z off=false)
    (full : List (Fault L)) (hd : full.Nodup) (inc : ∀ a j,slotFault a j ∈ full)
    (β : Fault L → ℝ) (η : ℝ) (ηpos : 0≤η)
    (hβ : ∀ u v, .doubleZ u v ∈ full → η≤β (.doubleZ u v))
    (hm : angleMass (activeAngles z (full.map (fun u => ⟨u,β u⟩))) ≤ 1) :
    8*η^2-angleMass (activeAngles z (full.map (fun u => ⟨u,β u⟩)))^4 ≤
      pauliFactors z (full.map (fun u => ⟨u,β u⟩)) -
      ∑ x, character z x*‖circuit (full.map (fun u => ⟨u,β u⟩)) (input L) x‖^2 := by
  let G : Fault L → Gate L := fun u => ⟨u,β u⟩
  let t := activeAngles z (full.map G)
  have mem {g : Gate L} (hg : g∈t) : g.op∈full ∧ g.angle=β g.op := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hg).1
    exact ⟨ha,rfl⟩
  obtain ⟨a,ha⟩ := cycle_has_degree_two z hz on off hon hoff
  obtain ⟨i,j,hij,rel⟩ := two_active_pair_relations z a ha
  let u := fun k : Fin 3 => slotFault a (pairedSlots k).1
  let v := fun k : Fin 3 => slotFault a (pairedSlots k).2
  have mG (k : Fin 3) (hk : k∈[i,j]) : G (u k)∈t ∧ G (v k)∈t := by
    obtain ⟨h1,h2,_⟩ := rel k hk
    have memG {p : Fault L} (hp : p∈full) (hs : character z p.mask = -1) : G p ∈ t := by
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p,hp,rfl⟩,by dsimp [G];norm_num [hs]⟩
    exact ⟨memG (inc _ _) h1,memG (inc _ _) h2⟩
  have hi := mG i (by simp)
  have hj := mG j (by simp)
  let s := [G (u i),G (v i),G (u j),G (v j)]
  have sN : s.Nodup := (twice_matched_distinct a hij).map (f:=G) (fun x y h => congrArg Gate.op h)
  have sS : s⊆t := by intro g hg;simp only [s,List.mem_cons,List.not_mem_nil,or_false] at hg;rcases hg with rfl|rfl|rfl|rfl <;> tauto
  obtain ⟨r,he⟩ := prefix_of_subset s t sN sS
  have pairN : (s++r).Pairwise (fun g h => 0≤pairTerm g h) := by
    have nd : ((s++r).map Gate.op).Nodup := by
      apply (he.map Gate.op).nodup
      have hh : ((full.map G).map Gate.op).Nodup := by simpa [List.map_map,G,Function.comp_def] using hd
      exact hh.sublist (List.filter_sublist.map _)
    have pw : (s++r).Pairwise (fun g h => g.op≠h.op) := List.pairwise_map.mp nd
    apply pw.imp_of_mem
    intro g h hg hh hne
    have mp {x : Gate L} (hx : x∈s++r) : ∀ u v,x.op= .doubleZ u v → 0≤x.angle := by
      obtain ⟨hn,hf⟩ := mem (he.mem_iff.mpr hx)
      intro u v heq
      rw [hf,heq]
      exact ηpos.trans (hβ _ _ (heq ▸ hn))
    exact nonnegative_cut_pair g h hne (mp hg) (mp hh)
  have low (k : Fin 3) (hk : k∈[i,j]) : 4*η^2 ≤ pairTerm (G (u k)) (G (v k)) := by
    have hc := (rel k hk).2.2
    have cutM : addMask (u k).mask (v k).mask ∈ cuts L :=
      Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hc.symm⟩
    obtain ⟨⟨p,q,hp⟩,⟨c,d,hc'⟩⟩ := paired_is_double a k
    have h1 : η ≤ β (u k) := by rw [show u k= .doubleZ p q from hp];apply hβ;rw [←hp];apply inc
    have h2 : η ≤ β (v k) := by rw [show v k= .doubleZ c d from hc'];apply hβ;rw [←hc'];apply inc
    simp only [G,pairTerm,cutM,if_true]
    nlinarith [mul_le_mul h1 h2 ηpos (ηpos.trans h1)]
  have q := cross_target (G (u i)) (G (v i)) (G (u j)) (G (v j)) r pairN
  have q' := cross_perm he
  change crossMass t=crossMass (G (u i)::G (v i)::G (u j)::G (v j)::r) at q'
  have h8 := physical_cut_pair_gap z (full.map G) hz hm
  change crossMass t-angleMass t^4 ≤ _ at h8
  change 8*η^2-angleMass t^4 ≤ _
  linarith [low i (by simp),low j (by simp)]

end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.TorusMeanLayout
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! Nine physical noise locations at each edge qubit of the square torus. -/
noncomputable section
namespace PeakedCircuits.Torus
open Decoding
open scoped Classical

def incidentFaults {L : ℕ} (e : Edge L) : Fin 9 → Fault L :=
  let u := e.2
  if e.1 then
    ![.singleZ e,slotFault u 2,slotFault u 3,slotFault u 4,
      slotFault (u+dx L) 3,slotFault (u+dx L) 5,slotFault (u+dx L) 7,
      .doubleZ e (true,u+dy L),.doubleZ (true,u-dy L) e]
  else
    ![.singleZ e,slotFault u 2,slotFault u 5,slotFault u 6,
      slotFault (u+dy L) 4,slotFault (u+dy L) 6,slotFault (u+dy L) 7,
      .doubleZ e (false,u+dx L),.doubleZ (false,u-dx L) e]

def touchesEdge {L : ℕ} (q : Edge L) : Fault L → Prop
  | .singleZ e => q=e
  | .doubleZ e f => q=e ∨ q=f

set_option maxHeartbeats 2000000 in
theorem incident_fault_table {L : ℕ} (u : Site L) (j : SlotKind) (e : Edge L)
    (h : touchesEdge e (allFault u j)) : ∃ i, incidentFaults e i = allFault u j := by
  cases j with
  | inl i =>
    fin_cases i <;> simp [allFault,slotFault,touchesEdge] at h
    all_goals first | subst e | rcases h with rfl|rfl
    all_goals first
      | (refine ⟨0,?_⟩; solve | simp [spoke,incidentFaults,allFault,slotFault])
      | (refine ⟨1,?_⟩; solve | simp [spoke,incidentFaults,allFault,slotFault])
      | (refine ⟨2,?_⟩; solve | simp [spoke,incidentFaults,allFault,slotFault])
      | (refine ⟨3,?_⟩; solve | simp [spoke,incidentFaults,allFault,slotFault])
      | (refine ⟨4,?_⟩; solve | simp [spoke,incidentFaults,allFault,slotFault])
      | (refine ⟨5,?_⟩; solve | simp [spoke,incidentFaults,allFault,slotFault])
      | (refine ⟨6,?_⟩; solve | simp [spoke,incidentFaults,allFault,slotFault])
  | inr d =>
    change e=(d,u) ∨ e=(d,u+(if d then dy L else dx L)) at h
    rcases h with rfl|rfl
    · exact ⟨7,by cases d <;> simp [incidentFaults,allFault]⟩
    · exact ⟨8,by cases d <;> simp [incidentFaults,allFault]⟩

private theorem active_touches {L : ℕ} [NeZero L] (z : Word L) (g : Fault L)
    (h : character z g.mask≠1) : ∃ e,z e=true ∧ touchesEdge e g := by
  cases g with
  | singleZ e =>
    refine ⟨e,?_,rfl⟩
    rw [Fault.mask,character_single] at h
    cases he : z e <;> simp_all
  | doubleZ e f =>
    rw [Fault.mask,character_add,character_single,character_single] at h
    by_cases he : z e=true
    · exact ⟨e,he,Or.inl rfl⟩
    refine ⟨f,?_,Or.inr rfl⟩
    cases hf : z f <;> simp_all

theorem cycle_active_count {L : ℕ} [NeZero L] (z : Word L) (full : List (Fault L))
    (hd : full.Nodup) (lay : ∀ g∈full,∃ a j,allFault a j=g) (β : Fault L → ℝ) :
    (activeAngles z (full.map fun g => ⟨g,β g⟩)).length ≤ 9*weight z := by
  let G : Fault L → Gate L := fun g => ⟨g,β g⟩
  let t := activeAngles z (full.map G)
  let U := Finset.univ.filter (fun e => z e=true)
  let V : Finset (Edge L × Fin 9) := U ×ˢ Finset.univ
  have hmap : (t.map Gate.op).Nodup := by
    have hh : ((full.map G).map Gate.op).Nodup := by simpa [List.map_map,G,Function.comp_def] using hd
    exact hh.sublist (List.filter_sublist.map _)
  have hsub : (t.map Gate.op).toFinset ⊆ V.image (fun p => incidentFaults p.1 p.2) := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
    obtain ⟨hf,ha⟩ := List.mem_filter.mp hg
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    obtain ⟨e,he,htt⟩ := active_touches z p (of_decide_eq_true ha)
    obtain ⟨a,j,rfl⟩ := lay p hp
    obtain ⟨i,hi⟩ := incident_fault_table a j e htt
    exact Finset.mem_image.mpr ⟨(e,i),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,he⟩,Finset.mem_univ _⟩,hi⟩
  have hh := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [List.toFinset_card_of_nodup hmap,List.length_map] at hh
  simpa [V,U,weight,Nat.mul_comm] using hh


def attachedPairs {L : ℕ} (full : List (Fault L)) (e : Edge L) : Finset (Fault L) :=
    full.toFinset.filter fun g => match g with
      | .singleZ _ => False
      | .doubleZ p q => e=p ∨ e=q

theorem at_most_eight_pairs {L : ℕ} (full : List (Fault L)) (e : Edge L)
    (lay : ∀ g∈full,∃ a j,allFault a j=g) : (attachedPairs full e).card ≤ 8 := by
  let I := (Finset.univ : Finset (Fin 9)).erase 0
  have hsub : attachedPairs full e ⊆ I.image (incidentFaults e) := by
    intro g hg
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hg
    obtain ⟨a,j,he⟩ := lay g (List.mem_toFinset.mp hm)
    cases g with
    | singleZ p => exact False.elim hp
    | doubleZ p q =>
      obtain ⟨i,hi⟩ := incident_fault_table a j e (he ▸ hp)
      rw [he] at hi
      have hn : i≠0 := by
        rintro rfl
        have hz : incidentFaults e 0 = .singleZ e := by cases e with | mk d u => cases d <;> rfl
        rw [hz] at hi;contradiction
      exact Finset.mem_image.mpr ⟨i,Finset.mem_erase.mpr ⟨hn,Finset.mem_univ _⟩,hi⟩
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (by decide)

/-- Original single-edge angles and controlled phases after decomposition. -/
def compiledAngles {L : ℕ} (full : List (Fault L)) (α : Edge L → ℝ) (θ : Fault L → ℝ) :
    Fault L → ℝ
  | .singleZ e => α e - (∑ g ∈ attachedPairs full e, θ g)/4
  | .doubleZ a b => θ (.doubleZ a b)/4

theorem compiled_small {L : ℕ} (full : List (Fault L)) (lay : ∀ g∈full,∃ a j,allFault a j=g)
    (α : Edge L → ℝ) (θ : Fault L → ℝ) (ε : ℝ) (hε : 0≤ε) (hα : ∀e,|α e|≤2*ε)
    (hθ : ∀ p q, .doubleZ p q∈full → θ (.doubleZ p q)∈Set.Icc ε (2*ε))
    (g : Fault L) (hg : g∈full) : |compiledAngles full α θ g| ≤ 6*ε := by
  cases g with
  | singleZ e =>
    have hb (u : Fault L) (hu : u∈attachedPairs full e) : |θ u|≤2*ε := by
      obtain ⟨hc,hd⟩ := Finset.mem_filter.mp hu
      cases u with
      | singleZ q => exact False.elim hd
      | doubleZ p q =>
        have hi := hθ p q (List.mem_toFinset.mp hc)
        simpa [abs_of_nonneg (hε.trans hi.1)] using hi.2
    have hc : ((attachedPairs full e).card:ℝ) ≤ 8 := by exact_mod_cast at_most_eight_pairs full e lay
    have hsum := (Finset.abs_sum_le_sum_abs θ (attachedPairs full e)).trans
      (Finset.sum_le_card_nsmul _ _ (2*ε) hb)
    rw [nsmul_eq_mul] at hsum
    change |α e-(∑ i∈attachedPairs full e,θ i)/4|≤_
    calc
      _ ≤ |α e|+|(∑ i∈attachedPairs full e,θ i)/4| := abs_sub _ _
      _ ≤ 6*ε := by rw [abs_div];norm_num;nlinarith [hα e,mul_le_mul_of_nonneg_right hc hε]
  | doubleZ p q =>
    have hi := hθ p q hg
    change |θ (.doubleZ p q)/4|≤_
    rw [abs_of_nonneg (div_nonneg (hε.trans hi.1) (by norm_num))]
    linarith [hi.2]

private theorem mass_per_gate {L : ℕ} (t : List (Gate L)) (ε : ℝ)
    (h : ∀ g∈t,|g.angle|≤6*ε) : angleMass t ≤ t.length*(12*ε) := by
  induction t with
  | nil => simp [angleMass]
  | cons g t ih =>
    have h1 := h g List.mem_cons_self
    have h2 := ih (fun j hj => h _ (List.mem_cons_of_mem _ hj))
    change |2*g.angle|+angleMass t ≤ _
    rw [abs_mul];simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    norm_num;linarith

/-- The physical MeanTest gap, with a uniform choice of the small-angle scale depending
only on the check weight bound W. The hypotheses eta <= 1 and eta^4 <= epsilon^2/4
apply to eta = 108 W epsilon. -/
theorem square_torus_meantest {L : ℕ} [NeZero L] [Fact (1<L)] (z : Word L)
    (hz : z∈cycles L) (on off : Edge L) (hon : z on=true) (hoff : z off=false)
    (full : List (Fault L)) (hd : full.Nodup) (inc : ∀ a j,slotFault a j ∈ full)
    (lay : ∀ g∈full,∃ a j,allFault a j=g)
    (α : Edge L → ℝ) (θ : Fault L → ℝ) (ε : ℝ) (hε : 0≤ε) (hα : ∀ e,|α e|≤2*ε)
    (hθ : ∀ p q, .doubleZ p q ∈full → θ (.doubleZ p q)∈Set.Icc ε (2*ε))
    (W : ℕ) (hw : weight z≤W)
    (hsmall : 108*(W:ℝ)*ε≤1) (hfour : (108*(W:ℝ)*ε)^4≤ε^2/4) :
    ε^2/4 ≤ pauliFactors z (full.map (fun g => ⟨g,compiledAngles full α θ g⟩)) -
        ∑ x, character z x * ‖circuit (full.map (fun g => ⟨g,compiledAngles full α θ g⟩)) (input L) x‖^2 := by
  let β := compiledAngles full α θ
  let t := activeAngles z (full.map fun g => ⟨g,β g⟩)
  have count : (t.length:ℝ) ≤ 9*(W:ℝ) := by
    exact_mod_cast (cycle_active_count z full hd lay β).trans (Nat.mul_le_mul_left _ hw)
  have mass := mass_per_gate t ε (by
    intro g hg
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hg).1
    exact compiled_small full lay α θ ε hε hα hθ p hp)
  have hM : angleMass t ≤ 108*(W:ℝ)*ε := by nlinarith [mul_le_mul_of_nonneg_right count hε]
  have hm0 : 0≤angleMass t := by apply List.sum_nonneg;intro v hv;obtain ⟨p,_,rfl⟩ := List.mem_map.mp hv;exact abs_nonneg _
  have hmain := torus_fourth_order_meantest z hz on off hon hoff full hd inc β (ε/4) (by positivity)
    (fun u v huv => by change ε/4≤θ (.doubleZ u v)/4;linarith [(hθ _ _ huv).1])
    (hM.trans hsmall)
  change 8*(ε/4)^2 - angleMass t^4 ≤ _ at hmain
  nlinarith [(pow_le_pow_left₀ hm0 hM 4).trans hfour]


theorem meantest_angle_range (W : ℕ) (ε : ℝ) (h0 : 0≤ε)
    (he : ε ≤ 1 / (2*(1+108*(W:ℝ))^2)) :
    108*(W:ℝ)*ε ≤ 1 ∧ (108*(W:ℝ)*ε)^4 ≤ ε^2/4 := by
  let M : ℝ := 108*W
  have hm : 0≤M := by dsimp [M];positivity
  have hd : 0<2*(1+M)^2 := by positivity
  have hc : ε*(2*(1+M)^2)≤1 := (le_div_iff₀ hd).mp he
  have h1 : M*ε≤1 := by nlinarith [mul_nonneg hm h0,mul_nonneg (sq_nonneg M) h0]
  have h2 : M^2*ε≤1/2 := by nlinarith [mul_nonneg hm h0]
  have h3 := sq_le_sq' (show -(1/2:ℝ)≤M^2*ε by nlinarith [mul_nonneg (sq_nonneg M) h0]) h2
  exact ⟨h1,by change (M*ε)^4≤_;nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg ε)]⟩

end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.TorusAngleBox
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace PeakedCircuits.Torus
open PeakedCircuits.AngleDegree PeakedCircuits.SmallBall
open MeasureTheory Set
open scoped BigOperators Real ComplexConjugate
noncomputable section

/-- A coordinate of a compiled circuit. For scaled original variables 2α and θ/2
the only changes to a compiled angle are 0, +t/2 and −t/2. -/
structure Axis (G : Type) (D : ℕ) where
  arc : Arc Unit D
  direction : G → Direction

def charts {G : Type} {D : ℕ} (axes : List (Axis G D)) := axes.map Axis.arc

def offsets {G : Type} {D : ℕ} : (axes : List (Axis G D)) → Coordinates (charts axes) → G → ℝ
  | [], _, _ => 0
  | a::s, xy, g => offsets s xy.1 g + angle 0 (a.direction g) xy.2

def programmed {G : Type} {D L : ℕ} (slots : List G) (op : G → Fault L) (o : G → ℝ)
    (axes : List (Axis G D)) (x : Coordinates (charts axes)) : List (Gate L) :=
  slots.map fun g => ⟨op g,o g+offsets axes x g⟩

def uses {G : Type} {D : ℕ} (slots : List G) (a : Axis G D) :=
  (slots.map (fun g => order (a.direction g))).sum

private theorem angle_split (o t : ℝ) (d : Direction) : angle o d t = o+angle 0 d t := by
  cases d <;> simp [angle,sub_eq_add_neg]

theorem offsets_measurable {G : Type} {D : ℕ} (axes : List (Axis G D)) (g : G) :
    Measurable (fun x => offsets axes x g) := by
  induction axes with
  | nil => exact measurable_const
  | cons a s ih =>
    change Measurable (fun xy : Coordinates (charts s) × ℝ => offsets s xy.1 g + angle 0 (a.direction g) xy.2)
    apply (ih.comp measurable_fst).add
    cases a.direction g <;> dsimp [angle] <;> fun_prop

private theorem circuit_measurable {X G : Type} [MeasurableSpace X] {L : ℕ} [NeZero L]
    (slots : List G) (op : G → Fault L) (a : G → X → ℝ) (ha : ∀ g, Measurable (a g))
    (ψ : State L) (x : Word L) :
    Measurable (fun t => circuit (slots.map (fun g => ⟨op g, a g t⟩)) ψ x) ∧
    Measurable (fun t => rawPauli (slots.map (fun g => ⟨op g, a g t⟩)) ψ x) := by
  induction slots generalizing x with
  | nil => exact ⟨measurable_const (a := ψ x),measurable_const (a := rawPauli [] ψ x)⟩
  | cons g gs ih =>
    let tail := fun t => gs.map (fun k => (⟨op k, a k t⟩ : Gate L))
    let u := PeakedCircuits.Decoding.addMask (op g).mask x
    have ex (t : X) : circuit (⟨op g, a g t⟩ :: tail t) ψ x =
        (Real.cos (a g t) : ℂ)*circuit (tail t) ψ x +
        Complex.I*(Real.sin (a g t) : ℂ)*circuit (tail t) ψ u :=
      congrArg (fun φ : State L => φ x) (circuit_rotate_comm (tail t) ⟨op g,a g t⟩ ψ)
    have hm := (ih x).1; have hm' := (ih u).1
    have hp := (ih x).2; have hp' := (ih u).2
    simp only [List.map_cons]
    constructor
    · change Measurable (fun t => circuit (⟨op g,a g t⟩::tail t) ψ x)
      simp_rw [ex]
      exact ((Complex.measurable_ofReal.comp (Real.continuous_cos.measurable.comp (ha g))).mul hm).add
        ((measurable_const.mul (Complex.measurable_ofReal.comp (Real.continuous_sin.measurable.comp (ha g)))).mul hm')
    · simp_rw [rawPauli_cons]
      exact (((Real.continuous_cos.measurable.comp (ha g)).pow_const 2).mul hp).add
        ((((Real.continuous_sin.measurable.comp (ha g)).pow_const 2).mul hp'))

def coherentEvent {L : ℕ} [NeZero L] (ψ : State L) (e : Word L → Bool) (gs : List (Gate L)) : ℝ :=
  ∑ x, if e x then ‖circuit gs ψ x‖^2 else 0
def pauliEvent {L : ℕ} [NeZero L] (ψ : State L) (e : Word L → Bool) (gs : List (Gate L)) : ℝ :=
  ∑ x, if e x then rawPauli gs ψ x else 0
def eventDet {L : ℕ} [NeZero L] (ψ : State L) (e f : Word L → Bool) (gs : List (Gate L)) : ℝ :=
  coherentEvent ψ e gs * pauliEvent ψ f gs - coherentEvent ψ f gs * pauliEvent ψ e gs

private theorem events_measurable {X G : Type} [MeasurableSpace X] {L : ℕ} [NeZero L]
    (slots : List G) (op : G → Fault L) (a : G → X → ℝ) (ha : ∀ g, Measurable (a g))
    (ψ : State L) (e : Word L → Bool) :
    Measurable (fun t => coherentEvent ψ e (slots.map (fun g => ⟨op g, a g t⟩))) ∧
    Measurable (fun t => pauliEvent ψ e (slots.map (fun g => ⟨op g, a g t⟩))) := by
  constructor
  · apply Finset.measurable_sum
    intro x _
    cases he : e x <;> simp only [he, Bool.false_eq_true, Bool.true_eq, if_false, if_true]
    · exact measurable_const
    · exact (circuit_measurable _ _ _ ha ψ x).1.norm.pow_const 2
  · apply Finset.measurable_sum
    intro x _
    cases he : e x <;> simp only [he, Bool.false_eq_true, Bool.true_eq, if_false, if_true]
    · exact measurable_const
    · exact (circuit_measurable _ _ _ ha ψ x).2

/-- Iterating the separately polynomial criterion on an actual additive gate schedule. -/
theorem circuit_slices {G : Type} {D L : ℕ} [NeZero L] (slots : List G) (op : G → Fault L)
    (o : G → ℝ) (axes : List (Axis G D)) (r : ℕ) (sparse : ∀ a ∈ axes, uses slots a ≤ r)
    (F : List (Gate L) → ℝ)
    (hm : ∀ (ax : List (Axis G D)) (base : G → ℝ), Measurable (fun x => F (programmed slots op base ax x)))
    (hpoly : ∀ (gs : List (VariableGate L)), occurrences gs ≤ r →
      ∃ p : Polynomial ℂ, p.natDegree ≤ D ∧ ∀ y, F (gateList gs y) = ‖p.eval (phase y)‖) :
    SlicePolynomial (charts axes) (fun x => F (programmed slots op o axes x)) := by
  induction axes generalizing o with
  | nil => trivial
  | cons a s ih =>
    refine ⟨hm _ _,?_,?_⟩
    · intro x
      let gs := slots.map (fun g => (⟨op g, o g + offsets s x g, a.direction g⟩ : VariableGate L))
      have hu : occurrences gs ≤ r := by simpa [occurrences,uses,gs,Function.comp_def] using sparse a (by simp)
      obtain ⟨p,hp,he⟩ := hpoly gs hu
      refine ⟨p,hp,fun y => ?_⟩
      rw [←he]
      simp only [programmed,gateList,gs,List.map_map,Function.comp_def, VariableGate.atAngle, offsets]
      apply congrArg F
      apply List.map_congr_left
      intro i _
      rw [angle_split (o i + offsets s x i)]; simp [add_assoc]
    · intro y
      let base := fun g => o g + angle 0 (a.direction g) y
      have eq : (fun x : Coordinates (charts s) => F (programmed slots op o (a::s) (x,y))) =
          fun x => F (programmed slots op base s x) := by
        funext x; congr 1
        simp [programmed,offsets,base,add_assoc,add_comm,add_left_comm]
      change SlicePolynomial (charts s) (fun x => F (programmed slots op o (a::s) (x,y)))
      rw [eq]; exact ih _ (fun k hk => sparse k (by simp [hk]))

theorem coherent_event_slices {G : Type} {D L : ℕ} [NeZero L] (slots : List G) (op : G → Fault L)
    (o : G → ℝ) (axes : List (Axis G D)) (r : ℕ) (sparse : ∀ a ∈ axes, uses slots a ≤ r)
    (hd : 2*r ≤ D) (ψ : State L) (e : Word L → Bool) :
    SlicePolynomial (charts axes) (fun x => coherentEvent ψ e (programmed slots op o axes x)) := by
  apply circuit_slices slots op o axes r sparse
  · intro ax base
    exact (events_measurable slots op _ (fun g => measurable_const.add (offsets_measurable ax g)) ψ e).1
  · intro gs hgs
    obtain ⟨p,hp,he⟩ := ((event_degree gs ψ e).1).modulus (D := D) (by omega)
    refine ⟨p,hp,fun t => ?_⟩
    have hn : 0 ≤ coherentEvent ψ e (gateList gs t) :=
      Finset.sum_nonneg (fun x _ => by split <;> positivity)
    have h1 := he t
    change ‖(coherentEvent ψ e (gateList gs t) : ℂ)‖ = _ at h1
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn] using h1

/-- For the determinant, a variable in at most three compiled rotations gives D=12
after clearing the Laurent shift, i.e. Fourier degree at most six. -/
theorem determinant_slices {G : Type} {D L : ℕ} [NeZero L] (slots : List G) (op : G → Fault L)
    (o : G → ℝ) (axes : List (Axis G D)) (r : ℕ) (sparse : ∀ a ∈ axes, uses slots a ≤ r)
    (hd : 4*r ≤ D) (ψ : State L) (e f : Word L → Bool) :
    SlicePolynomial (charts axes) (fun x => |eventDet ψ e f (programmed slots op o axes x)|) := by
  apply circuit_slices slots op o axes r sparse (fun gs => |eventDet ψ e f gs|)
  · intro ax base
    let ha := fun g : G => (measurable_const (a := base g)).add (offsets_measurable ax g)
    obtain ⟨a,b⟩ := events_measurable slots op _ ha ψ e
    obtain ⟨c,d⟩ := events_measurable slots op _ ha ψ f
    exact continuous_abs.measurable.comp ((a.mul d).sub (c.mul b))
  · intro gs hgs
    obtain ⟨pe,qe⟩ := event_degree gs ψ e
    obtain ⟨pf,qf⟩ := event_degree gs ψ f
    have h := ((pe.mul qf).sub (pf.mul qe)).modulus (D := D) (by omega)
    simpa only [coherentEvent,pauliEvent,←Complex.ofReal_mul,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,eventDet] using h

end
end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.TorusSeparation
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! Uniform-angle separation for the original RZ and controlled-phase parameters.
A controlled phase contributes at just three compiled positions. Every row is
tested on the same random circuit. -/
namespace PeakedCircuits.Torus
open PeakedCircuits.AngleDegree PeakedCircuits.SmallBall MeasureTheory Set
noncomputable section

/-- The coordinate t is 2α for a single rotation and θ/2 for a controlled phase. -/
def originalDirection {L : ℕ} (parameter slot : Fault L) : Direction :=
  match parameter with
  | .singleZ e => if slot = .singleZ e then .plus else .fixed
  | .doubleZ e f => if slot = .doubleZ e f then .plus
    else if slot = .singleZ e ∨ slot = .singleZ f then .minus else .fixed

def originalAxis {L D : ℕ} (arc : Arc Unit D) (p : Fault L) : Axis (Fault L) D :=
  ⟨arc,originalDirection p⟩

private def affected {L : ℕ} : Fault L → Finset (Fault L)
  | .singleZ e => {.singleZ e}
  | .doubleZ e f => {.doubleZ e f, .singleZ e, .singleZ f}

private theorem affected_small {L : ℕ} (p : Fault L) : (affected p).card ≤ 3 := by
  cases p with
  | singleZ e => simp [affected]
  | doubleZ e f =>
    dsimp [affected]
    calc
      _ ≤ _ := Finset.card_insert_le _ _
      _ ≤ 3 := by have := Finset.card_insert_le (Fault.singleZ e) ({Fault.singleZ f} : Finset (Fault L)); simp at *; omega

private theorem affected_order {L : ℕ} (p g : Fault L) :
    order (originalDirection p g) = if g ∈ affected p then 1 else 0 := by
  cases p with
  | singleZ e => by_cases h : g = .singleZ e <;> simp [originalDirection,h,affected,order]
  | doubleZ e f =>
    by_cases h : g = .doubleZ e f <;> by_cases j : g = .singleZ e <;>
      by_cases k : g = .singleZ f <;> simp [h,j,k,originalDirection,affected,order]

private theorem kept_count {α : Type} [DecidableEq α] (s : Finset α) (l : List α)
    (hl : l.Nodup) : (l.map (fun z => if z ∈ s then 1 else 0)).sum ≤ s.card := by
  induction l generalizing s with
  | nil => simp
  | cons g l ih =>
    obtain ⟨hg,hh⟩ := List.nodup_cons.mp hl
    by_cases h : g ∈ s
    · have he : l.map (fun z => if z ∈ s then 1 else 0) =
          l.map (fun z => if z ∈ s.erase g then 1 else 0) := by
        apply List.map_congr_left
        intro z hz
        have : z ≠ g := fun he => hg (he ▸ hz)
        simp [this]
      simp only [List.map_cons,List.sum_cons,if_pos h,he]
      have h₁ := ih (s.erase g) hh
      have h₂ := Finset.card_erase_add_one h
      omega
    · simpa [h] using ih s hh

/-- Each original angle varies at most three distinct compiled rotations. -/
theorem original_axis_uses {L D : ℕ} (slots : List (Fault L)) (hd : slots.Nodup)
    (arc : Arc Unit D) (p : Fault L) : uses slots (originalAxis arc p) ≤ 3 := by
  simpa [uses,originalAxis,affected_order] using (kept_count (affected p) slots hd).trans (affected_small p)

theorem boxFactor_le_pow {D : ℕ} (s : List (Arc Unit D)) (c K : ℝ) (hc : 1/2 < c)
    (hK : 1 ≤ K) (h : ∀ a ∈ s, 1+a.factor+a.factor/(c-1/2) ≤ K) :
    boxFactor s c ≤ K^s.length := by
  induction s with
  | nil => simp [boxFactor]
  | cons a s ih =>
    change (1+a.factor+a.factor/(c-1/2))*boxFactor s c ≤ K^(s.length+1)
    rw [pow_succ']
    exact mul_le_mul (h a (by simp)) (ih (fun j hj => h j (by simp [hj])))
      (le_trans zero_le_one (one_le_boxFactor s hc)) (by linarith)

def detExponent : ℝ := 1/16
def detBase : ℝ := ((1/2:ℝ)^12)^detExponent

theorem detBase_half : 1/2 < detBase := by
  unfold detBase detExponent
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
    (by norm_num : ((12:ℕ):ℝ)*(1/16:ℝ)<1)

theorem simultaneous_event_det_tail {L : ℕ} [NeZero L] {S G : Type} [Fintype S]
    (slots : List G) (op : G → Fault L) (o : G → ℝ) (axes : List (Axis G 12))
    (hs : ∀ a ∈ axes, uses slots a ≤ 3) (ψ : State L) (e f : S → Word L → Bool)
    (w : Coordinates (charts axes)) (u W : ℝ) (hu : 0<u) (hW : 0<W)
    (hw : ∀ z, W ≤ |eventDet ψ (e z) (f z) (programmed slots op o axes w)|) :
    (boxLaw (charts axes)).real {x | ∃ z, |eventDet ψ (e z) (f z) (programmed slots op o axes x)| < u} ≤
      Fintype.card S * (boxFactor (charts axes) detBase * (u/W)^detExponent / detBase) := by
  classical
  let F z x := |eventDet ψ (e z) (f z) (programmed slots op o axes x)|
  calc
    _ ≤ ∑ z : S, (boxLaw (charts axes)).real {x | F z x < u} := by
      convert measureReal_iUnion_fintype_le (μ := boxLaw (charts axes))
        (fun z : S => {x | F z x < u}) using 2
      ext x; simp [F]
    _ ≤ ∑ _z : S, boxFactor (charts axes) detBase * (u/W)^detExponent / detBase := by
      apply Finset.sum_le_sum
      intro z _
      have hh := slice_relative_tail (D := 12) (by decide) (charts axes) (F z)
        (determinant_slices slots op o axes 3 hs (by decide) ψ (e z) (f z)) w
        (abs_nonneg _) detExponent (u/W) (by norm_num [detExponent])
        (by norm_num [detExponent]) (div_pos hu hW)
      apply (measureReal_mono (μ := boxLaw (charts axes)) _).trans hh
      intro x hx
      apply (show F z x < u from hx).trans_le
      calc
        u = W*(u/W) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (hw z) (div_nonneg hu.le hW.le)
    _ = _ := by simp

/-- Logarithmic blocks, simultaneously for all complementary rows. Here K bounds
the one-coordinate factors, m bounds the number of active original angles per face,
and C bounds the block size relative to log n. -/
theorem typical_event_det {L : ℕ} [NeZero L] {S G : Type} [Fintype S]
    (slots : List G) (op : G → Fault L) (o : G → ℝ) (axes : List (Axis G 12))
    (hs : ∀ a ∈ axes, uses slots a ≤ 3) (ψ : State L) (e f : S → Word L → Bool)
    (w : Coordinates (charts axes)) (b m : ℕ) (K C t A n : ℝ)
    (hrows : Fintype.card S ≤ 2^b) (hm : axes.length ≤ m*b)
    (hK : 1 ≤ K) (hfactor : ∀ a ∈ charts axes, 1+a.factor+a.factor/(detBase-1/2) ≤ K)
    (hw : ∀ z, (1/4:ℝ)^b ≤ |eventDet ψ (e z) (f z) (programmed slots op o axes w)|)
    (hn : 2 ≤ n) (hb : (b:ℝ) ≤ C*Real.log n)
    (hA : t+1+C*Real.log (2*K^m*(4:ℝ)^detExponent) ≤ A*detExponent) :
    (boxLaw (charts axes)).real {x | ∃ z, |eventDet ψ (e z) (f z) (programmed slots op o axes x)| < n^(-A)} ≤ n^(-t) := by
  let u := n^(-A)
  have hn0 : 0 < n := by linarith
  have hu : 0 < u := Real.rpow_pos_of_pos hn0 _
  have hp : 0 < (1/4:ℝ)^b := by positivity
  have hc := detBase_half
  have hc0 : 0 < detBase := by linarith
  have hfrac : 1/detBase ≤ 2 := (div_le_iff₀ hc0).mpr (by linarith)
  have hrows' : (Fintype.card S:ℝ) ≤ 2^b := by exact_mod_cast hrows
  have hbox := boxFactor_le_pow (charts axes) detBase K hc hK hfactor
  have hf : boxFactor (charts axes) detBase ≤ (K^m)^b := hbox.trans (by
    rw [←pow_mul]; apply pow_le_pow_right₀ hK; simpa [charts] using hm)
  have he : (u / (1/4:ℝ)^b)^detExponent = u^detExponent*((4:ℝ)^detExponent)^b := by
    rw [div_pow,one_pow,div_div_eq_mul_div,div_one,Real.mul_rpow hu.le (by positivity),
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤4),mul_comm (b:ℝ) detExponent,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤4)]
  have hfour : 1 ≤ (4:ℝ)^detExponent := Real.one_le_rpow (by norm_num) (by norm_num [detExponent])
  have hKm : 1 ≤ K^m := one_le_pow₀ hK
  have hL := one_le_mul_of_one_le_of_one_le (show 1 ≤ 2*K^m by linarith) hfour
  have hfinal := log_block_exponent n (2*K^m*(4:ℝ)^detExponent) C (t+1) A detExponent b
    (by linarith) hL hb hA
  have hmain := simultaneous_event_det_tail slots op o axes hs ψ e f w u _ hu hp hw
  have hf0 : 0 ≤ boxFactor (charts axes) detBase := zero_le_one.trans (one_le_boxFactor _ hc)
  apply hmain.trans
  rw [he,div_eq_mul_one_div]
  calc
    _ ≤ 2^b * (((K^m)^b * (u^detExponent*((4:ℝ)^detExponent)^b)) * 2) := by
      gcongr
    _ = 2 * ((2*K^m*(4:ℝ)^detExponent)^b * u^detExponent) := by simp only [mul_pow]; ring
    _ ≤ n*n^(-(t+1)) := mul_le_mul hn hfinal (by positivity) hn0.le
    _ = n^(-t) := by
      rw [show -(t+1) = (-t)-1 by ring,Real.rpow_sub hn0,Real.rpow_one]; field_simp

end
end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.TorusOriginalLocality
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace PeakedCircuits.Torus
open PeakedCircuits.AngleDegree
open scoped Classical
noncomputable section

private def touched {L : ℕ} (f : Site L) : Fault L → Prop
 | .singleZ e => face (single e) f = true
 | .doubleZ e g => face (single e) f = true ∨ face (single g) f = true

private theorem spoke_near {L : ℕ} {u f : Site L} (j : Fin 4) (h : face (single (spoke u j)) f = true) :
    ∃ i, nearSite f i = u := by
  obtain ⟨i,h⟩ := spoke_on_corner u f j h
  fin_cases i
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩

private theorem double_near {L : ℕ} {u f : Site L} (i j : Fin 4)
    (h : touched f (.doubleZ (spoke u i) (spoke u j))) : ∃ k, nearSite f k = u :=
  h.elim (spoke_near i) (spoke_near j)

private theorem split_xor (a b : Bool) (h : (a ^^ b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp_all

private theorem from_pair {L : ℕ} (u f : Site L) (j : SlotKind) (h : touched f (allFault u j)) :
    ∃ i, nearSite f i = u := by
  cases j with
  | inl j =>
    fin_cases j
    · exact spoke_near 0 h
    · exact spoke_near 1 h
    all_goals exact double_near _ _ h
  | inr dir =>
    cases dir with
    | false =>
      change face (single (false,u)) f = true ∨ face (single (false,u+dx L)) f = true at h
      rcases h with h | h
      · exact spoke_near 1 h
      · rw [single_face] at h
        rcases split_xor _ _ h with h | h
        · exact ⟨4,sub_eq_iff_eq_add.mpr (of_decide_eq_true h)⟩
        · exact ⟨0,by simpa [nearSite] using of_decide_eq_true h⟩
    | true =>
      change face (single (true,u)) f = true ∨ face (single (true,u+dy L)) f = true at h
      rcases h with h | h
      · exact spoke_near 0 h
      · rw [single_face] at h
        rcases split_xor _ _ h with h | h
        · exact ⟨5,sub_eq_iff_eq_add.mpr (of_decide_eq_true h)⟩
        · exact ⟨0,by simpa [nearSite] using of_decide_eq_true h⟩

private theorem original_near {L : ℕ} (u f : Site L) (j : SlotKind) (slot : Fault L)
    (h : originalDirection (allFault u j) slot ≠ .fixed)
    (hactive : face slot.mask f = true) : ∃ i, nearSite f i = u := by
  by_cases he : slot = allFault u j
  · exact active_near_site u f j (he ▸ hactive)
  apply from_pair u f j
  generalize hz : allFault u j = p at *
  cases p with
  | singleZ e => simp [originalDirection,he] at h
  | doubleZ e g =>
    simp only [originalDirection,if_neg he] at h
    by_cases h' : slot = .singleZ e ∨ slot = .singleZ g
    · rcases h' with rfl | rfl
      · exact Or.inl hactive
      · exact Or.inr hactive
    · simp [h'] at h

/-- Even an original controlled phase whose own two-edge mask cancels on the
block can affect a compiled one-edge rotation. Accounting for these parameters
still leaves at most 60 original angles per face. -/
theorem original_parameter_count {L : ℕ} [NeZero L] {B : Type} [Fintype B] (v : B ↪ Site L)
    (P : Finset (Slot L)) (hp : ∀ p ∈ P, ∃ (g : Fault L) (i : B),
      originalDirection (allFault p.1 p.2) g ≠ .fixed ∧ face g.mask (v i) = true) :
    P.card ≤ 60*Fintype.card B := by
  have hsub : P ⊆ (sitesOf v) ×ˢ (Finset.univ : Finset SlotKind) := by
    intro p h
    obtain ⟨g,i,hd,hg⟩ := hp p h
    obtain ⟨j,hj⟩ := original_near p.1 (v i) p.2 g hd hg
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,hj⟩,Finset.mem_univ _⟩
  have hc : (sitesOf v).card ≤ Fintype.card B*6 := by
    simpa [sitesOf,Fintype.card_prod] using
      (Finset.card_image_le (s := Finset.univ) (f := fun p : B × Fin 6 => nearSite (v p.1) p.2))
  have h := Finset.card_le_card hsub
  simp only [Finset.card_product,Finset.card_univ,SlotKind,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin] at h
  omega

end
end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.TorusOriginalAngles
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace PeakedCircuits.Torus
open PeakedCircuits.AngleDegree PeakedCircuits.SmallBall
noncomputable section

def parameterAxes {L D : ℕ} (P : List (Fault L)) (arc : Fault L → Arc Unit D) :=
  P.map fun p => originalAxis (arc p) p

def anglePoint {L D : ℕ} (arc : Fault L → Arc Unit D) (value : Fault L → ℝ) :
    (P : List (Fault L)) → Coordinates (charts (parameterAxes P arc))
  | [] => ()
  | p::P => (anglePoint arc value P,value p)

theorem assigned_offsets {L D : ℕ} (P : List (Fault L)) (arc : Fault L → Arc Unit D)
    (value : Fault L → ℝ) (g : Fault L) :
    offsets (parameterAxes P arc) (anglePoint arc value P) g =
      (P.map (fun p => angle 0 (originalDirection p g) (value p))).sum := by
  induction P with
  | nil => rfl
  | cons p P ih => exact (congrArg (·+angle 0 (originalDirection p g) (value p)) ih).trans (add_comm _ _)

private def sideTerm {L : ℕ} (β : Fault L → ℝ) : Fault L → Fault L → ℝ
  | .doubleZ a b, .singleZ e => if e=a ∨ e=b then -(β (.doubleZ a b)) else 0
  | _, _ => 0

def compensatedPoint {L : ℕ} (P : List (Fault L)) (β : Fault L → ℝ) (g : Fault L) :=
  2 * (β g - (P.map (fun p => sideTerm β p g)).sum)

private theorem cross_on_pair {L : ℕ} (P : List (Fault L)) (β : Fault L → ℝ) (a b : Edge L) :
    (P.map (fun p => sideTerm β p (.doubleZ a b))).sum = 0 := by
  induction P with
  | nil => rfl
  | cons p P ih => cases p <;> simp [sideTerm,ih]

private theorem compensated_entry {L : ℕ} (P : List (Fault L)) (β : Fault L → ℝ) (p g : Fault L) :
    angle 0 (originalDirection p g) (compensatedPoint P β p) =
    if p=g then compensatedPoint P β p/2 else sideTerm β p g := by
  by_cases h : p=g
  · subst g; cases p <;> simp [originalDirection,angle]
  cases p with
  | singleZ e => simp [originalDirection,Ne.symm h,h,angle,sideTerm]
  | doubleZ a b =>
    cases g with
    | singleZ e =>
      simp only [h,if_false,originalDirection,reduceCtorEq,Fault.singleZ.injEq,sideTerm]
      by_cases hs : e=a ∨ e=b <;> simp [hs,angle,compensatedPoint,cross_on_pair]
    | doubleZ c d => simp [originalDirection,Ne.symm h,h,sideTerm,angle]

/-- Set θ/2 on each controlled-phase coordinate and 2α on each single-edge
coordinate. This simultaneously attains every prescribed compiled angle,
including assignments outside the angle sampling intervals. -/
theorem realize_angles {L D : ℕ} (P : List (Fault L)) (hd : P.Nodup) (arc : Fault L → Arc Unit D)
    (β : Fault L → ℝ) (g : Fault L) (hg : g ∈ P) :
    offsets (parameterAxes P arc) (anglePoint arc (compensatedPoint P β) P) g = β g := by
  rw [assigned_offsets]
  simp_rw [compensated_entry]
  rw [List.sum_map_ite_eq,List.count_eq_one_of_mem hd hg]
  have he : sideTerm β g g = 0 := by cases g <;> rfl
  simp only [he,sub_zero,one_smul,compensatedPoint]
  ring

/-- An arbitrary selected list of the available compiled rotations has a
simultaneous original-angle assignment. -/
theorem realize_schedule {L D : ℕ} (P slots : List (Fault L)) (hd : P.Nodup)
    (hp : ∀ g ∈ slots, g ∈ P) (arc : Fault L → Arc Unit D) (β : Fault L → ℝ) :
    ∃ w : Coordinates (charts (parameterAxes P arc)),
      programmed slots id (fun _ => 0) (parameterAxes P arc) w = slots.map (fun g => ⟨g,β g⟩) := by
  refine ⟨anglePoint arc (compensatedPoint P β) P,?_⟩
  apply List.map_congr_left
  intro g hg
  simp [realize_angles P hd arc β g (hp g hg)]

end
end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.TorusMarginalAngles
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace PeakedCircuits.Torus
open PeakedCircuits.AngleDegree PeakedCircuits.SmallBall MeasureTheory Set
noncomputable section

/-- The full product law projected onto those original angles that can affect a
chosen collection of compiled slots. Dropped coordinates act trivially on them. -/
inductive SelectParameters {L : ℕ} (slots : List (Fault L)) :
    List (Fault L) → List (Fault L) → Type
  | nil : SelectParameters slots [] []
  | keep (p : Fault L) {P Q} (h : SelectParameters slots P Q) : SelectParameters slots (p::P) (p::Q)
  | drop (p : Fault L) {P Q} (h : SelectParameters slots P Q)
      (fixed : ∀ g ∈ slots, originalDirection p g = .fixed) : SelectParameters slots (p::P) Q

def selectParameters {L : ℕ} (slots : List (Fault L)) (P : List (Fault L)) :
    SelectParameters slots P (P.filter (fun p => slots.any (fun g => decide (originalDirection p g ≠ .fixed)))) := by
  induction P with
  | nil => exact .nil
  | cons p P ih =>
    rw [List.filter_cons]
    split
    · exact .keep p ih
    · rename_i h; apply SelectParameters.drop p ih
      simpa using h

def projectAngles {L D : ℕ} {slots P Q} (arc : Fault L → Arc Unit D) (h : SelectParameters slots P Q) :
    Coordinates (charts (parameterAxes P arc)) → Coordinates (charts (parameterAxes Q arc)) :=
  match h with
  | .nil => id
  | .keep _ h => Prod.map (projectAngles arc h) id
  | .drop _ h _ => (projectAngles arc h) ∘ Prod.fst

theorem project_law {L D : ℕ} {slots P Q} (arc : Fault L → Arc Unit D) (h : SelectParameters slots P Q) :
    MeasurePreserving (projectAngles arc h) (boxLaw (charts (parameterAxes P arc))) (boxLaw (charts (parameterAxes Q arc))) := by
  induction h with
  | nil => exact MeasurePreserving.id _
  | keep p h ih => exact ih.prod (MeasurePreserving.id _)
  | drop p h fixed ih =>
    apply ih.comp
    exact ⟨measurable_fst,by change Measure.map Prod.fst ((boxLaw _).prod (arc p).law) = _; simp only [Measure.map_fst_prod,measure_univ,one_smul]; rfl⟩

theorem project_offsets {L D : ℕ} {slots P Q} (arc : Fault L → Arc Unit D) (h : SelectParameters slots P Q)
    (x : Coordinates (charts (parameterAxes P arc))) (g : Fault L) (hg : g∈slots) :
    offsets (parameterAxes P arc) x g = offsets (parameterAxes Q arc) (projectAngles arc h x) g := by
  induction h with
  | nil => rfl
  | keep p h ih => exact congrArg (·+angle 0 (originalDirection p g) x.2) (ih x.1)
  | drop p h fixed ih =>
    change offsets _ x.1 g + angle 0 (originalDirection p g) x.2 = _
    rw [fixed g hg]; simpa [angle,parameterAxes,projectAngles] using ih x.1

theorem project_schedule {L D : ℕ} {slots P Q} (arc : Fault L → Arc Unit D) (h : SelectParameters slots P Q)
    (o : Fault L → ℝ) (x : Coordinates (charts (parameterAxes P arc))) :
    programmed slots id o (parameterAxes P arc) x =
      programmed slots id o (parameterAxes Q arc) (projectAngles arc h x) := by
  apply List.map_congr_left
  intro g hg
  simp only [project_offsets arc h x g hg]

end
end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.TorusLocality
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! Exact locality for every event depending on the face word of a fixed block,
before or after grouping the outcomes into syndrome and logical labels. -/
noncomputable section
namespace PeakedCircuits.Torus
open Decoding
open scoped Classical

def faceEvent {L : ℕ} {V : Type*} (v : V ↪ Site L) (f : (V → Bool) → Bool) (x : Word L) : Bool :=
  f (readFaces v x)

def eventProject {L : ℕ} [NeZero L] (event : Word L → Bool) : State L →ₗ[ℂ] State L where
  toFun ψ := (WithLp.equiv 2 _).symm fun x => if event x then ψ x else 0
  map_add' ψ χ := by ext x; change (if _ then ψ x + χ x else 0) = _; split <;> simp_all
  map_smul' c ψ := by ext x; change (if _ then c*ψ x else 0) = _; split <;> simp_all

theorem event_probability {L : ℕ} [NeZero L] (event : Word L → Bool) (gs : List (Gate L))
    (ψ : State L) : coherentEvent ψ event gs = ‖eventProject event (circuit gs ψ)‖^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  unfold coherentEvent
  apply Finset.sum_congr rfl
  intro x _
  change _ = ‖if event x then circuit gs ψ x else 0‖^2
  split <;> simp

private theorem inactive_faces {L : ℕ} {V : Type*} [Fintype V] (v : V ↪ Site L) (g : Gate L)
    (hg : active v g = false) : readFaces v g.op.mask = fun _ => false := by
  simp only [active,decide_eq_false_iff_not,not_exists] at hg
  funext i
  exact Bool.eq_false_iff.mpr (hg i)

private theorem inactive_projection {L : ℕ} [NeZero L] {V : Type*} [Fintype V] (v : V ↪ Site L)
    (f : (V → Bool) → Bool) (g : Gate L) (hg : active v g = false) (ψ : State L) :
    eventProject (faceEvent v f) (rotate g ψ) = rotate g (eventProject (faceEvent v f) ψ) := by
  ext x
  have h : readFaces v (addMask g.op.mask x) = readFaces v x := by
    rw [readFaces_add,inactive_faces v g hg]
    funext i; simp [addMask]
  change (if f (readFaces v x) then (Real.cos g.angle : ℂ)*ψ x + Complex.I*(Real.sin g.angle : ℂ)*ψ (addMask g.op.mask x) else 0) =
    (Real.cos g.angle : ℂ)*(if f (readFaces v x) then ψ x else 0) + Complex.I*(Real.sin g.angle : ℂ)*
      (if f (readFaces v (addMask g.op.mask x)) then ψ (addMask g.op.mask x) else 0)
  rw [h];split <;> simp

theorem coherent_face_locality {L : ℕ} [NeZero L] {V : Type*} [Fintype V] (v : V ↪ Site L)
    (f : (V → Bool) → Bool) (gs : List (Gate L)) (ψ : State L) :
    coherentEvent ψ (faceEvent v f) gs = coherentEvent ψ (faceEvent v f) (gs.filter (active v)) := by
  simp only [event_probability]
  congr 1
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    cases hg : active v g with
    | true =>
      simp only [List.filter_cons,hg,Bool.true_eq,if_true]
      exact ih (rotate g ψ)
    | false =>
      simp only [List.filter_cons,hg,Bool.false_eq_true,if_false]
      change ‖eventProject _ (circuit gs (rotate g ψ))‖ = _
      rw [circuit_rotate_comm,inactive_projection v f g hg,rotate_norm,ih]

private theorem pauli_face_cons {L : ℕ} [NeZero L] {V : Type*} (v : V ↪ Site L)
    (f : (V → Bool) → Bool) (g : Gate L) (gs : List (Gate L)) (ψ : State L) :
    pauliEvent ψ (faceEvent v f) (g::gs) = Real.cos g.angle^2 * pauliEvent ψ (faceEvent v f) gs +
      Real.sin g.angle^2 * pauliEvent ψ (faceEvent v (fun y => f (addMask (readFaces v g.op.mask) y))) gs := by
  let e := xorEquiv g.op.mask
  have hex (x : Word L) : readFaces v (e x) = addMask (readFaces v g.op.mask) (readFaces v x) :=
    readFaces_add _ _ _
  have hshift : (∑ x, if faceEvent v f x then rawPauli gs ψ (e x) else 0) =
    pauliEvent ψ (faceEvent v (fun y => f (addMask (readFaces v g.op.mask) y))) gs := by
    apply Fintype.sum_equiv e
    intro x
    have hh : addMask (readFaces v g.op.mask) (readFaces v (e x)) = readFaces v x := by
      rw [hex];funext i; simp [addMask]
    simp only [faceEvent,hh] <;> rfl
  rw [←hshift]
  unfold pauliEvent
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases hx : faceEvent v f x <;> simp [hx,rawPauli_cons,e,xorEquiv]

theorem pauli_face_locality {L : ℕ} [NeZero L] {V : Type*} [Fintype V] (v : V ↪ Site L)
    (f : (V → Bool) → Bool) (gs : List (Gate L)) (ψ : State L) :
    pauliEvent ψ (faceEvent v f) gs = pauliEvent ψ (faceEvent v f) (gs.filter (active v)) := by
  induction gs generalizing f with
  | nil => rfl
  | cons g gs ih =>
    rw [pauli_face_cons]
    cases hg : active v g with
    | true =>
      simp only [List.filter_cons,hg,Bool.true_eq,if_true]
      rw [pauli_face_cons, ih f, ih (fun y => f (addMask (readFaces v g.op.mask) y))]
    | false =>
      simp only [List.filter_cons,hg,Bool.false_eq_true,if_false]
      have same : (fun y => f (addMask (readFaces v g.op.mask) y)) = f := by
        funext y;congr 1; rw [inactive_faces v g hg];funext i; simp [addMask]
      rw [same,ih,←add_mul]
      simp [add_comm,Real.sin_sq_add_cos_sq]

theorem face_determinant_locality {L : ℕ} [NeZero L] {V : Type*} [Fintype V] (v : V ↪ Site L)
    (f h : (V → Bool) → Bool) (gs : List (Gate L)) (ψ : State L) :
    eventDet ψ (faceEvent v f) (faceEvent v h) gs =
      eventDet ψ (faceEvent v f) (faceEvent v h) (gs.filter (active v)) := by
  unfold eventDet
  rw [coherent_face_locality v f gs,coherent_face_locality v h gs,
    pauli_face_locality v f gs,pauli_face_locality v h gs]

end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.TorusSchedule
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! A geometric witness on any enumeration of the entire square-torus layout. -/
noncomputable section
namespace PeakedCircuits.Torus
open PeakedCircuits.Decoding
open scoped Classical

theorem circuit_perm {L : ℕ} [NeZero L] {gs fs : List (Gate L)} (hp : gs.Perm fs)
    (ψ : State L) : circuit gs ψ = circuit fs ψ := by
  induction hp generalizing ψ with
  | nil => rfl
  | cons g h ih => exact ih (rotate g ψ)
  | swap g f gs =>
    exact congrArg (circuit gs) (circuit_rotate_comm [g] f ψ)
  | trans _ _ ih jh => exact (ih ψ).trans (jh ψ)

theorem rawPauli_perm {L : ℕ} [NeZero L] {gs fs : List (Gate L)} (hp : gs.Perm fs)
    (ψ : State L) (x : Word L) : rawPauli gs ψ x = rawPauli fs ψ x := by
  induction hp generalizing x with
  | nil => rfl
  | cons g h ih => simp only [rawPauli_cons,ih]
  | swap g f gs =>
    simp only [rawPauli_cons]
    have he : addMask g.op.mask (addMask f.op.mask x) = addMask f.op.mask (addMask g.op.mask x) := by
      funext i; simp only [addMask,Bool.xor_left_comm]
    rw [he]; ring
  | trans _ _ ih jh => exact (ih x).trans (jh x)

private theorem filter_zero {L : ℕ} [NeZero L] {I : Type*} (gs : List I)
    (op : I → Gate L) (p : I → Bool) (h : ∀ i, p i = false → (op i).angle = 0)
    (ψ : State L) (x : Word L) :
    circuit (gs.map op) ψ = circuit ((gs.filter p).map op) ψ ∧
    rawPauli (gs.map op) ψ x = rawPauli ((gs.filter p).map op) ψ x := by
  induction gs generalizing ψ x with
  | nil => exact ⟨rfl,rfl⟩
  | cons i gs ih =>
    cases hi : p i with
    | false =>
      simp only [List.filter_cons,hi,Bool.false_eq_true,if_false,List.map_cons]
      have ht : rotate (op i) ψ = ψ := by
        ext z; change (Real.cos (op i).angle : ℂ)*ψ z + Complex.I*(Real.sin (op i).angle : ℂ)*_ = _
        simp [h i hi]
      change circuit (gs.map op) (rotate (op i) ψ) = _ ∧ _
      rw [ht,rawPauli_cons]; simpa [h i hi] using ih ψ x
    | true =>
      simp only [List.filter_cons,hi,Bool.true_eq,if_true,List.map_cons]
      refine ⟨(ih (rotate (op i) ψ) x).1,?_⟩
      simp only [rawPauli_cons,(ih ψ x).2,(ih ψ (addMask (op i).op.mask x)).2]

/-- Any distinct tagged list of circuit locations can be placed in an arbitrary full
enumeration, with all unused angles set to zero. -/
theorem pad_slots {L : ℕ} [NeZero L] {I : Type*} [DecidableEq I]
    (op : I → Fault L) (full : List I) (hn : full.Nodup)
    (tags : List (I × ℝ)) (ht : (tags.map Prod.fst).Nodup)
    (covers : ∀ i ∈ tags.map Prod.fst, i ∈ full) :
    ∃ t : I → ℝ, ∀ (ψ : State L) (x : Word L),
      let F := full.map fun i => (⟨op i,t i⟩ : Gate L)
      let S := tags.map fun p => (⟨op p.1,p.2⟩ : Gate L)
      circuit F ψ = circuit S ψ ∧ rawPauli F ψ x = rawPauli S ψ x := by
  let keys := tags.map Prod.fst
  let t (i : I) : ℝ := if h : ∃ p ∈ tags, Prod.fst p = i then h.choose.2 else 0
  have agree (p : I × ℝ) (hp : p ∈ tags) : t p.1 = p.2 := by
    have hh : ∃ q ∈ tags, Prod.fst q = p.1 := ⟨p,hp,rfl⟩
    have inj := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ ht)).mp ht
    dsimp only [t]; rw [dif_pos hh,inj hh.choose hh.choose_spec.1 p hp hh.choose_spec.2]
  let keep := fun i => decide (i ∈ keys)
  have perm : (full.filter keep).Perm keys := by
    apply (List.perm_ext_iff_of_nodup (hn.filter _) ht).2
    intro i
    change i ∈ full.filter keep ↔ i ∈ keys
    simp only [List.mem_filter,keep,decide_eq_true_eq]
    exact ⟨And.right, fun hi => ⟨covers i hi,hi⟩⟩
  let gate := fun i => (⟨op i,t i⟩ : Gate L)
  have maps : keys.map gate = tags.map fun p => (⟨op p.1,p.2⟩ : Gate L) := by
    rw [show keys = tags.map Prod.fst from rfl,List.map_map]
    apply List.map_congr_left; intro p hp; simp [gate,agree p hp]
  refine ⟨t,fun ψ x => ?_⟩
  have ze (i : I) (hi : keep i = false) : (gate i).angle = 0 := by
    have hn : ¬ ∃ p ∈ tags, Prod.fst p = i := by simpa [keep,keys,List.mem_map] using hi
    exact dif_neg hn
  obtain ⟨hc,hp⟩ := filter_zero full gate keep ze ψ x
  change circuit (full.map gate) ψ = _ ∧ rawPauli (full.map gate) ψ x = _
  rw [←maps,hc,hp]
  exact ⟨circuit_perm (perm.map gate) ψ, rawPauli_perm (perm.map gate) ψ x⟩

def rootSlot {L : ℕ} (o f : Site L) : Slot L := (f,.inl (if f.1 = o.1 then 0 else 1))

@[simp] theorem root_slot_fault {L : ℕ} (o f : Site L) :
    allFault (rootSlot o f).1 (rootSlot o f).2 = .singleZ (rootEdge o f) := by
  by_cases he : f.1 = o.1 <;> simp [rootSlot,rootEdge,he] <;> rfl

def faceEquals {L : ℕ} [NeZero L] (s : Finset (Site L)) (y : s → Bool) : Word L → Bool :=
  faceEvent (faceEmb s) (fun z => decide (z = y))

private theorem quarter_post {L : ℕ} [NeZero L] (a : Site L) (gs : List (Gate L))
    (ψ : State L) (x : Word L) :
    rawPauli (quarter (horizontal a)::quarter (vertical a)::gs) ψ x = pauliPost a (rawPauli gs ψ) x := by
  have hc : Real.cos (Real.pi/4)^2 = 1/2 := by rw [Real.cos_pi_div_four]; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hs : Real.sin (Real.pi/4)^2 = 1/2 := by rw [Real.sin_pi_div_four]; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  simp only [rawPauli_cons,quarter,pauliPost,hc,hs]; ring

/-- A pair of star rotations applies the two physical laws used in the
geometric witness theorem. The calculation is unchanged by padding the circuit. -/
private theorem event_of_star_laws {L : ℕ} [NeZero L] (s : Finset (Site L))
    (a : Site L) (gs allGates : List (Gate L))
    (hall : ∀ x : Word L,
      let sparse := quarter (horizontal a)::quarter (vertical a)::gs
      circuit allGates (input L) = circuit sparse (input L) ∧
      rawPauli allGates (input L) x = rawPauli sparse (input L) x) :
    ∀ y : s → Bool,
    let ψ := circuit gs (input L)
    let P := fun z => cellMass (faceEmb s) z
      (rotate (quarter (horizontal a)) (rotate (quarter (vertical a)) ψ))
    let Q := fun z => lawCell (faceEmb s) z (pauliPost a (rawPauli gs (input L)))
    eventDet (input L) (faceEquals s y) (faceEquals s (complement y)) allGates =
      P y * Q (complement y) - P (complement y) * Q y := by
  have hc : circuit allGates (input L) =
      rotate (quarter (horizontal a)) (rotate (quarter (vertical a)) (circuit gs (input L))) := by
    rw [(hall (fun _ => false)).1]
    exact (circuit_rotate_comm (quarter (vertical a)::gs) _ _).trans
      (congrArg _ (circuit_rotate_comm gs _ _))
  have hp (x : Word L) : rawPauli allGates (input L) x =
      pauliPost a (rawPauli gs (input L)) x :=
    (hall x).2.trans (quarter_post _ _ _ _)
  have coh (y : s → Bool) : coherentEvent (input L) (faceEquals s y) allGates =
    cellMass (faceEmb s) y (rotate (quarter (horizontal a)) (rotate (quarter (vertical a))
      (circuit gs (input L)))) := by
    simp [coherentEvent,faceEquals,faceEvent,cellMass,hc]
  have pau (y : s → Bool) : pauliEvent (input L) (faceEquals s y) allGates =
      lawCell (faceEmb s) y (pauliPost a (rawPauli gs (input L))) := by
    simp [pauliEvent,faceEquals,faceEvent,lawCell,hp]
    apply Finset.sum_congr rfl; intro x _; split <;> simp_all
  exact fun y => by simp only [eventDet,coh,pau]

/-- The witness uses the actual slot at each of the two star pairs and each
single-edge location on the rooted tree. All other compiled angles are zero. -/
theorem full_layout_witness {L : ℕ} [NeZero L] [Fact (1 < L)] (s : Finset (Site L))
    (h : s.Nonempty) (o : Site L) (ho : o ∉ s)
    (full : List (Slot L)) (hn : full.Nodup) (covers : ∀ i, i ∈ full) :
    ∃ t : Slot L → ℝ, ∀ y : s → Bool,
      |eventDet (input L) (faceEquals s y) (faceEquals s (complement y)) (full.map (slotGate t))| =
        ((1/2 : ℝ)^s.card)^2 := by
  obtain ⟨a,gs,_,_,hnd,hgeo,hw⟩ := exists_tagged_square_torus_witness s h o ho
  let H : Slot L := (a,.inl 3)
  let V : Slot L := (a,.inl 6)
  let key := fun g : Gate L => rootSlot o (gateSource g)
  let tags : List (Slot L × ℝ) := (H,Real.pi/4)::(V,Real.pi/4)::gs.map (fun g => (key g,g.angle))
  have separate (f : Site L) : rootSlot o f ≠ H ∧ rootSlot o f ≠ V := by
    by_cases he : f.1 = o.1 <;> simp [rootSlot,H,V,he]
  have hinj : Function.Injective (rootSlot o) := fun i j hh => congrArg Prod.fst hh
  have hkey : (gs.map key).Nodup := by
    simpa [key,List.map_map,Function.comp_def] using hnd.map hinj
  have hH : H ∉ gs.map key := by
    intro hg; obtain ⟨g,_,he⟩ := List.mem_map.mp hg
    exact (separate (gateSource g)).1 he
  have hV : V ∉ gs.map key := by
    intro hg; obtain ⟨g,_,he⟩ := List.mem_map.mp hg
    exact (separate (gateSource g)).2 he
  have hHV : H ≠ V := by simp [H,V]
  have tagsnd : (tags.map Prod.fst).Nodup := by
    simpa [tags,List.map_map,Function.comp_def,hHV,hH,hV] using hkey
  let fault := fun i : Slot L => allFault i.1 i.2
  obtain ⟨t,ht⟩ := pad_slots fault full hn tags tagsnd (fun i _ => covers i)
  let sparse := quarter (horizontal a)::quarter (vertical a)::gs
  have eqgate (g : Gate L) (hg : g ∈ gs) : (⟨fault (key g),g.angle⟩ : Gate L) = g := by
    have hh : fault (key g) = g.op := (root_slot_fault o (gateSource g)).trans (hgeo g hg).symm
    cases g; congr
  have eqmap : (tags.map fun p => (⟨fault p.1,p.2⟩ : Gate L)) = sparse := by
    change _ :: _ :: ((gs.map _).map _) = _ :: _ :: gs
    congr 2
    rw [List.map_map]
    exact (List.map_congr_left (g := id) eqgate).trans (List.map_id _)
  have hall (x : Word L) := ht (input L) x
  change ∀ x : Word L, circuit (full.map (slotGate t)) (input L) = _ ∧ _ at hall
  simp only [eqmap] at hall
  exact ⟨t, fun y => by rw [event_of_star_laws s a gs _ hall y]; exact hw y⟩


/-- The same full-layout witness for schedules indexed by physical faults. The
schedule may contain any additional faults, provided it includes the torus layout. -/
theorem fault_layout_witness {L : ℕ} [NeZero L] [Fact (1 < L)] (s : Finset (Site L))
    (h : s.Nonempty) (o : Site L) (ho : o ∉ s)
    (full : List (Fault L)) (hn : full.Nodup)
    (covers : ∀ u k, allFault u k ∈ full) :
    ∃ β : Fault L → ℝ, ∀ y : s → Bool,
      |eventDet (input L) (faceEquals s y) (faceEquals s (complement y))
        (full.map fun g => ⟨g,β g⟩)| = ((1/2 : ℝ)^s.card)^2 := by
  obtain ⟨a,gs,_,_,hnd,hgeo,hw⟩ := exists_tagged_square_torus_witness s h o ho
  let root := fun f : Site L => Fault.singleZ (rootEdge o f)
  have hg (g : Gate L) (hg : g ∈ gs) : g.op = root (gateSource g) := hgeo _ hg
  have inj : Function.Injective root := by
    intro f f' he
    have hs := congrArg (fun z => gateSource (⟨z,0⟩ : Gate L)) he
    change gateSource (treeGate o (fun _ => 0) f) = gateSource (treeGate o (fun _ => 0) f') at hs
    simpa using hs
  have eqops : gs.map Gate.op = (gs.map gateSource).map root := by
    rw [List.map_map];exact List.map_congr_left hg
  have ndops : (gs.map Gate.op).Nodup := eqops ▸ hnd.map inj
  have hsingle (e f : Edge L) : Fault.doubleZ e f ∉ gs.map Gate.op := by
    rw [eqops]; intro hh
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hh
    contradiction
  have hh : horizontal a ≠ vertical a := by simp [horizontal,vertical,spoke]
  let tags : List (Fault L × ℝ) := (horizontal a,Real.pi/4)::(vertical a,Real.pi/4)::
    gs.map (fun g => (g.op,g.angle))
  have tagsnd : (tags.map Prod.fst).Nodup := by
    simpa [tags,List.map_map,Function.comp_def,hh,hsingle _ _,
      show horizontal a ∉ gs.map Gate.op from hsingle _ _,show vertical a ∉ gs.map Gate.op from hsingle _ _] using ndops
  have coverTags (i : Fault L) (hi : i ∈ tags.map Prod.fst) : i ∈ full := by
    simp only [tags,List.map_cons,List.map_map,Function.comp_def,List.mem_cons] at hi
    rcases hi with rfl | rfl | hi
    · exact covers a (.inl 3)
    · exact covers a (.inl 6)
    · obtain ⟨g,hg',rfl⟩ := List.mem_map.mp hi
      rw [hgeo g hg',←root_slot_fault o (gateSource g)]; exact covers _ _
  obtain ⟨β,hβ⟩ := pad_slots id full hn tags tagsnd coverTags
  have eqmap : (tags.map fun p => (⟨id p.1,p.2⟩ : Gate L)) =
      quarter (horizontal a)::quarter (vertical a)::gs := by
    change _ :: _ :: ((gs.map _).map _) = _ :: _ :: gs
    congr 2
    rw [List.map_map]
    exact (List.map_congr_left (g := id) (fun (g : Gate L) (_ : g ∈ gs) => rfl)).trans (List.map_id _)
  have hall (x : Word L) := hβ (input L) x
  dsimp only at hall
  simp only [eqmap] at hall
  simp only [id_eq] at hall
  exact ⟨β,fun y => by rw [event_of_star_laws s a gs _ hall y];exact hw y⟩

/-- Removing compiled gates that leave the entire measured block fixed
preserves the same physical witness for all its complementary rows. -/
theorem active_fault_layout_witness {L : ℕ} [NeZero L] [Fact (1 < L)] (s : Finset (Site L))
    (h : s.Nonempty) (o : Site L) (ho : o ∉ s)
    (full : List (Fault L)) (hn : full.Nodup) (covers : ∀ u k, allFault u k ∈ full) :
    ∃ β : Fault L → ℝ, ∀ y : s → Bool,
      let keep := fun g : Fault L => active (faceEmb s) ⟨g,0⟩
      |eventDet (input L) (faceEquals s y) (faceEquals s (complement y))
        ((full.filter keep).map fun g => ⟨g,β g⟩)| = ((1/2 : ℝ)^s.card)^2 := by
  obtain ⟨β,hβ⟩ := fault_layout_witness s h o ho full hn covers
  refine ⟨β, fun y => ?_⟩
  have hloc := face_determinant_locality (faceEmb s) (fun z => decide (z=y))
    (fun z => decide (z=complement y)) (full.map (fun g => (⟨g,β g⟩ : Gate L))) (input L)
  have hm : ((full.map (fun g => (⟨g,β g⟩ : Gate L))).filter (active (faceEmb s))) =
       (full.filter (fun g => active (faceEmb s) ⟨g,0⟩)).map (fun g => (⟨g,β g⟩ : Gate L)) := by
    rw [List.filter_map]; rfl
  rw [hm] at hloc
  exact (congrArg abs hloc.symm).trans (hβ y)

end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.TorusBlockGap
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! The block determinant for a full physical square-torus circuit at random
original RZ and controlled-phase angles. All block face strings are tested on
one draw. The geometric witness and the number of original angles are derived. -/
namespace PeakedCircuits.Torus
open PeakedCircuits.Decoding PeakedCircuits.AngleDegree PeakedCircuits.SmallBall MeasureTheory Set
open scoped Classical
noncomputable section

def layout (L : ℕ) [NeZero L] : Finset (Fault L) :=
  Finset.univ.image (fun i : Slot L => allFault i.1 i.2)

private def relevant {L : ℕ} (slots : List (Fault L)) (p : Fault L) :=
  slots.any (fun g => decide (originalDirection p g ≠ .fixed))

private def activeOps {L : ℕ} [NeZero L] (s : Finset (Site L)) (P : List (Fault L)) :=
  P.filter (fun g => active (faceEmb s) ⟨g,0⟩)

private theorem local_angle_count {L : ℕ} [NeZero L] (s : Finset (Site L)) (P : List (Fault L))
    (hP : P.Nodup) (hs : ∀ p ∈ P, p ∈ layout L) :
    (P.filter (relevant (activeOps s P))).length ≤ 60*s.card := by
  let pred := relevant (activeOps s P)
  let V := Finset.univ.filter (fun j : Slot L => pred (allFault j.1 j.2) = true)
  have hV : V.card ≤ 60*Fintype.card s := by
    apply original_parameter_count (faceEmb s)
    intro p hp
    obtain ⟨g,hg,hd⟩ := List.any_eq_true.mp (Finset.mem_filter.mp hp).2
    obtain ⟨i,hi⟩ := of_decide_eq_true (List.mem_filter.mp hg).2
    exact ⟨g,i,of_decide_eq_true hd,hi⟩
  have hsub : (P.filter pred).toFinset ⊆ V.image (fun j : Slot L => allFault j.1 j.2) := by
    intro p hp
    obtain ⟨hin,hr⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hs p hin)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,rfl⟩
  rw [←List.toFinset_card_of_nodup (hP.filter _)]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simpa using hV))

private theorem filter_schedule {L : ℕ} [NeZero L] (s : Finset (Site L)) (P : List (Fault L))
    (β : Fault L → ℝ) :
    (P.map (fun p => (⟨p,β p⟩ : Gate L))).filter (active (faceEmb s)) =
      (activeOps s P).map (fun p => ⟨p,β p⟩) := by
  rw [List.filter_map]
  rfl

theorem square_torus_all_rows_gap {L : ℕ} [NeZero L] [Fact (1<L)]
    (s : Finset (Site L)) (hb0 : s.Nonempty) (o : Site L) (ho : o∉s)
    (arc : Fault L → Arc Unit 12) (K C t A n : ℝ) (hn : 2≤n)
    (hb : (s.card:ℝ) ≤ C*Real.log n) (hK : 1≤K)
    (hfac : ∀ p ∈ layout L, 1+(arc p).factor+(arc p).factor/(detBase-1/2) ≤ K)
    (hA : t+1+C*Real.log (2*K^60*(4:ℝ)^detExponent) ≤ A*detExponent) :
    let P := (layout L).toList
    let ax := parameterAxes P arc
    (boxLaw (charts ax)).real {x | ∃ y : s → Bool,
      |eventDet (input L) (faceEquals s y) (faceEquals s (complement y))
        (programmed P id (fun _ => 0) ax x)| < n^(-A)} ≤ n^(-t) := by
  let P := (layout L).toList
  let slots := activeOps s P
  let Q := P.filter (relevant slots)
  let ax := parameterAxes Q arc
  let select : SelectParameters slots P Q := selectParameters slots P
  have hp : P.Nodup := Finset.nodup_toList _
  have hs : slots.Nodup := hp.filter _
  have hq : Q.Nodup := hp.filter _
  have hin (p) (h : p∈P) : p∈layout L := Finset.mem_toList.mp h
  have hin' (g) (hg : g∈slots) : g∈Q := by
    apply List.mem_filter.mpr
    refine ⟨(List.mem_filter.mp hg).1,List.any_eq_true.mpr ⟨g,hg,?_⟩⟩
    cases g <;> simp [originalDirection]
  have hc (u : Site L) (k : SlotKind) : allFault u k ∈ P :=
    Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨(u,k),Finset.mem_univ _,rfl⟩)
  obtain ⟨β,hβ⟩ := fault_layout_witness s hb0 o ho P hp hc
  obtain ⟨w,hw⟩ := realize_schedule Q slots hq hin' arc β
  let row := fun (y : s → Bool) (gs : List (Gate L)) =>
    eventDet (input L) (faceEquals s y) (faceEquals s (complement y)) gs
  have loc (y : s → Bool) (b : Fault L → ℝ) :
      row y (P.map (fun g => ⟨g,b g⟩)) = row y (slots.map (fun g => ⟨g,b g⟩)) := by
    change eventDet _ (faceEvent _ _) (faceEvent _ _) _ = _
    exact (face_determinant_locality _ _ _ _ _).trans (by rw [filter_schedule]; rfl)
  have wit (y : s → Bool) : (1/4:ℝ)^s.card ≤ |row y (programmed slots id (fun _ => 0) ax w)| := by
    rw [hw,←loc y β]; change _ ≤ |eventDet _ _ _ _|; rw [hβ]
    rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have localbd := typical_event_det slots id (fun _ => 0) ax (by
    intro a ha
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    exact original_axis_uses slots hs _ _)
    (input L) (faceEquals s) (fun y => faceEquals s (complement y)) w s.card 60 K C t A n
    (by simp) (by simpa [ax,parameterAxes] using local_angle_count s P hp hin) hK (by
      intro a ha
      obtain ⟨q,hq',rfl⟩ := List.mem_map.mp ha
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hq'
      exact hfac p (hin p (List.mem_filter.mp hp').1)) wit hn hb hA
  let E := {x : Coordinates (charts ax) | ∃ y : s → Bool, |row y (programmed slots id (fun _ => 0) ax x)| < n^(-A)}
  have push := (project_law arc select).measure_preimage_le E
  have hpush := ENNReal.toReal_mono (measure_ne_top _ _) push
  apply (measureReal_mono (μ := boxLaw (charts (parameterAxes P arc))) _).trans (hpush.trans localbd)
  intro x hx
  obtain ⟨y,hy⟩ := hx
  refine ⟨y,?_⟩
  change |row y _| < _ at hy ⊢
  have lr := loc y (fun g => 0+offsets (parameterAxes P arc) x g)
  change row y (programmed P id (fun _ => 0) _ x) = row y (programmed slots id (fun _ => 0) _ x) at lr
  rw [lr,project_schedule arc select] at hy
  exact hy

private def uniformInterval (a b : ℝ) (hab : a<b) : Arc Unit 12 where
  left := a
  right := b
  positive := hab
  cells := ⌈(b-a)/Real.pi⌉₊
  short := (div_le_iff₀ Real.pi_pos).mp (Nat.le_ceil _)
  powers := fun _ => 0
  degree := by decide
  witness := 1
  unit := by simp

/-- These are the laws of the scaled coordinates 2α and θ/2, respectively,
for α uniform on [0,2ε] and θ uniform on [ε,2ε]. -/
def nativeAngleArc {L : ℕ} (ε : ℝ) (he : 0<ε) : Fault L → Arc Unit 12
  | .singleZ _ => uniformInterval 0 (4*ε) (by positivity)
  | .doubleZ .. => uniformInterval (ε/2) ε (by linarith)

private def arcCost (a : Arc Unit 12) := 1+a.factor+a.factor/(detBase-1/2)
def nativeGapConstant (ε : ℝ) (he : 0<ε) :=
  max 1 (max (arcCost (uniformInterval 0 (4*ε) (by positivity)))
    (arcCost (uniformInterval (ε/2) ε (by linarith))))

/-- Appendix G with the two specified native angle intervals, every fixed
positive width ε, the actual cycle-state circuit, and no witness or locality
hypotheses. The same exponent works simultaneously for all syndromes of B. -/
theorem native_offpeak_gap {L : ℕ} [NeZero L] [Fact (1<L)]
    (s : Finset (Site L)) (hb0 : s.Nonempty) (o : Site L) (ho : o∉s)
    (ε C t n : ℝ) (he : 0<ε) (hn : 2≤n) (hb : (s.card:ℝ) ≤ C*Real.log n) :
    let K := nativeGapConstant ε he
    let A := 16*(t+1+C*Real.log (2*K^60*(4:ℝ)^detExponent))
    let P := (layout L).toList
    let ax := parameterAxes P (nativeAngleArc ε he)
    (boxLaw (charts ax)).real {x | ∃ y : s → Bool,
      |eventDet (input L) (faceEquals s y) (faceEquals s (complement y))
        (programmed P id (fun _ => 0) ax x)| < n^(-A)} ≤ n^(-t) := by
  apply square_torus_all_rows_gap s hb0 o ho _ (nativeGapConstant ε he) C t _ n hn hb (le_max_left _ _)
  · intro p _
    cases p with
    | singleZ a => exact (le_max_left _ _).trans (le_max_right _ _)
    | doubleZ a b => exact (le_max_right _ _).trans (le_max_right _ _)
  · dsimp only [detExponent]; linarith

end
end PeakedCircuits.Torus
end

-- Source module: PeakedCircuits.TorusMeanCorollary
section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-! Uniform physical MeanTest calibration in the canonical complete torus schedule. -/
noncomputable section
namespace PeakedCircuits.Torus
open Decoding
open scoped Classical

/-- For fixed W and 0 < epsilon <= (2(1+108W)^2)^(-1), every nonempty
weight-at-most-W cycle check in the full circuit has the claimed mean gap.
The absent-edge condition is automatic whenever W is less than 2 L^2. -/
theorem canonical_square_torus_meantest {L : ℕ} [NeZero L] [Fact (1<L)]
    (W : ℕ) (hW : W<2*L^2) (z : Word L) (hz : z∈cycles L) (hw0 : 0<weight z) (hw : weight z≤W)
    (α : Edge L → ℝ) (θ : Fault L → ℝ) (ε : ℝ) (hε : 0<ε)
    (he : ε≤1/(2*(1+108*(W:ℝ))^2)) (hα : ∀ e,|α e|≤2*ε)
    (hθ : ∀ p q,.doubleZ p q ∈layout L → θ (.doubleZ p q)∈Set.Icc ε (2*ε)) :
    let P := (layout L).toList
    let gs := P.map (fun g => (⟨g,compiledAngles P α θ g⟩ : Gate L))
    ε^2/4 ≤ pauliFactors z gs - ∑ x,character z x * ‖circuit gs (input L) x‖^2 := by
  have ho : ∃ e,z e=true := by
    by_contra! no
    have hh (x) : z x=false := by simpa using no x
    simp [weight,hh] at hw0
  have hf : ∃ e,z e=false := by
    by_contra! no
    have hh (x) : z x=true := by simpa using no x
    simp [weight,hh,Edge,Site,Fintype.card_prod,ZMod.card] at hw
    nlinarith
  obtain ⟨on,ha⟩ := ho
  obtain ⟨off,hb⟩ := hf
  have hsmall := meantest_angle_range W ε hε.le he
  apply square_torus_meantest z hz on off ha hb (layout L).toList (Finset.nodup_toList _) _ _ α θ ε hε.le hα _ W hw hsmall.1 hsmall.2
  · intro a j
    exact Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨(a,.inl j),Finset.mem_univ _,rfl⟩)
  · intro g hg
    obtain ⟨p,_,hh⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hg)
    exact ⟨p.1,p.2,hh⟩
  · intro p q h
    exact hθ p q (Finset.mem_toList.mp h)
end PeakedCircuits.Torus
end


end

section
-- NativeThreshold

namespace PeakedCircuits.Torus
noncomputable section
/-- The native circuit includes every torus rotation, with independent
single rotations alpha and controlled-phase angles theta. -/
def nativeCircuit {L : ℕ} [NeZero L] (α : Edge L→ℝ) (θ : Fault L→ℝ) : List (Gate L) :=
    (layout L).toList.map (fun g => ⟨g,compiledAngles (layout L).toList α θ g⟩)

end
end PeakedCircuits.Torus


/-! The original physical-angle formulation of Lemma C.1 in arXiv:2510.05262v2. -/
namespace PeakedCircuits.Torus.Submitted
open Decoding
open scoped Classical
noncomputable section

/-- Both signs are allowed on every physical single-qubit and two-qubit gate. -/
theorem signed_compiled_angle {L : ℕ} [NeZero L] (α : Edge L→ℝ) (θ : Fault L→ℝ)
    (η : ℝ) (hn : 0≤η) (hα : ∀ e,|α e|≤η)
    (hθ : ∀ p q, .doubleZ p q∈layout L → |θ (.doubleZ p q)|≤η)
    (g : Fault L) (hg : g∈layout L) :
    |compiledAngles (layout L).toList α θ g| ≤ 3*η := by
  let P := (layout L).toList
  have lay (u : Fault L) (hu : u∈P) : ∃ a j,allFault a j=u := by
    obtain ⟨s,_,h⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hu : u∈layout L)
    exact ⟨s.1,s.2,h⟩
  cases g with
  | singleZ e =>
    have each (u) (hu : u∈attachedPairs P e) : |θ u|≤η := by
      obtain ⟨hm,cond⟩ := Finset.mem_filter.mp hu
      cases u with
      | singleZ _ => exact False.elim cond
      | doubleZ p q => exact hθ p q (Finset.mem_toList.mp (List.mem_toFinset.mp hm))
    have eight : ((attachedPairs P e).card:ℝ)≤8 := by exact_mod_cast at_most_eight_pairs P e lay
    have bound := (Finset.abs_sum_le_sum_abs θ (attachedPairs P e)).trans
      (Finset.sum_le_card_nsmul _ _ η each)
    rw [nsmul_eq_mul] at bound
    change |α e-(∑ u∈attachedPairs P e, θ u)/4| ≤ 3*η
    calc
      _ ≤ |α e|+|(∑ u∈attachedPairs P e, θ u)/4| := abs_sub _ _
      _ ≤ _ := by rw [abs_div]; norm_num; nlinarith [hα e,mul_le_mul_of_nonneg_right eight hn]
  | doubleZ p q =>
    change |θ (.doubleZ p q)/4|≤3*η
    rw [abs_div]; norm_num; linarith [hθ p q hg]

/-- A fixed positive physical threshold works for all system sizes. -/
def physicalThreshold : ℝ := ((1/2:ℝ)^61)^8/3

theorem physicalThreshold_pos : 0<physicalThreshold := by unfold physicalThreshold; positivity

/-- Lemma C.1, including the map from original gates to the native circuit and
the union bound over every retained block. The min-weight decoder uses its fixed
tie rule, so the same statement includes blocks of even size. -/
theorem logarithmic_native_threshold {L : ℕ} [NeZero L] {I : Type*} [Fintype I]
    (B : I→Type*) [∀ i,Fintype (B i)] (v : ∀ i,B i ↪ Site L) (root : ∀ i,B i)
    (b : ℕ) (hmin : ∀ i,b≤Fintype.card (B i)) (a : ℝ)
    (hblocks : Fintype.card I ≤ Fintype.card (Edge L))
    (hlog : (a+1)*Real.logb 2 (Fintype.card (Edge L)) ≤ b)
    (α : Edge L → ℝ) (θ : Fault L → ℝ) (hα : ∀ e,|α e|≤physicalThreshold)
    (hθ : ∀ p q, .doubleZ p q∈layout L → |θ (.doubleZ p q)|≤physicalThreshold) :
    (∑ x : Word L, if ∃ i, failed (v i) (root i) x then
       ‖circuit (nativeCircuit α θ) (input L) x‖^2 else 0) ≤
       (Fintype.card (Edge L):ℝ)^(-a) := by
  classical
  let P := (layout L).toList
  let interpret (s : Slot L) := allFault s.1 s.2
  have exists_slot (g : {u // u∈P}) : ∃ s : Slot L, interpret s=g.val := by
    obtain ⟨s,_,h⟩ := Finset.mem_image.mp (Finset.mem_toList.mp g.property : g.val∈layout L)
    exact ⟨s,h⟩
  let select := fun g => Classical.choose (exists_slot g)
  have right (g) : interpret (select g)=g.val := Classical.choose_spec (exists_slot g)
  have inj : Function.Injective select := fun x y h => Subtype.ext ((right x).symm.trans ((congrArg interpret h).trans (right y)))
  let slots := P.attach.map select
  have distinct : slots.Nodup := (List.nodup_attach.mpr (Finset.nodup_toList _)).map inj
  let t (s : Slot L) := compiledAngles P α θ (interpret s)
  have bound (s) (hs : s∈slots) : |t s|≤((1/2:ℝ)^61)^8 := by
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hs
    have f := signed_compiled_angle α θ physicalThreshold physicalThreshold_pos.le hα hθ g.val
      (Finset.mem_toList.mp g.property)
    change |compiledAngles P α θ (interpret (select g))|≤_
    rw [right]; apply f.trans; dsimp [physicalThreshold]; linarith
  have same : slots.map (slotGate t) = nativeCircuit α θ := by
    rw [show slots=P.attach.map select from rfl,List.map_map]
    calc
      _ = P.attach.map (fun g=> (⟨g.val,compiledAngles P α θ g.val⟩ : Gate L)) := by
        apply List.map_congr_left; intro g _
        change (⟨interpret (select g), compiledAngles P α θ (interpret (select g))⟩ : Gate L)=_
        rw [right]
      _ = _ := List.attach_map_val (l:=P) (f:=fun g=> (⟨g,compiledAngles P α θ g⟩ : Gate L))
  have h := square_torus_any_failure B v root b hmin slots distinct t bound
  rw [same] at h
  exact h.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hblocks) (by positivity)).trans
    (logarithmic_block_bound _ b Fintype.card_pos a hlog))

end
end PeakedCircuits.Torus.Submitted

end

section
-- TorusGeometry

namespace HiddenCodeSampling.NativeTorus

open PeakedCircuits.Torus
noncomputable section

variable {L : ℕ} [NeZero L]

def bit : ZMod 2 ≃ Bool where
  toFun x := decide (x ≠ 0)
  invFun x := if x then 1 else 0
  left_inv x := by rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x with rfl | rfl <;> decide
  right_inv x := by cases x <;> decide

@[simp] theorem bit_zero : bit 0 = false := rfl
@[simp] theorem bit_one : bit 1 = true := rfl
@[simp] theorem bit_add (a b : ZMod 2) : bit (a+b) = (bit a ^^ bit b) := by
  rcases (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) a with rfl | rfl <;>
    rcases (by decide : ∀ b : ZMod 2, b=0 ∨ b=1) b with rfl | rfl <;> decide

def siteEquiv (L : ℕ) [NeZero L] : TVertex L ≃ Site L :=
  (ZMod.finEquiv L).toEquiv.prodCongr (ZMod.finEquiv L).toEquiv

def edgeEquiv (L : ℕ) [NeZero L] : TEdge L ≃ Edge L where
  toFun e := (decide (e.2.2 = 0), siteEquiv L (e.1,e.2.1))
  invFun e := ((siteEquiv L).symm e.2 |>.1, ((siteEquiv L).symm e.2).2, if e.1 then 0 else 1)
  left_inv := by
    rintro ⟨x,y,d⟩
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) d with rfl | rfl <;> simp
  right_inv := by
    rintro ⟨d,v⟩
    cases d <;> simp

def wordEquiv (L : ℕ) [NeZero L] : (TEdge L → ZMod 2) ≃ Word L := (edgeEquiv L).arrowCongr bit

def labels (L : ℕ) [NeZero L] : (TVertex L → ZMod 2) ≃ (Site L → Bool) :=
  (siteEquiv L).arrowCongr bit

@[simp] theorem word_apply (x : TEdge L → ZMod 2) (e : TEdge L) :
    wordEquiv L x (edgeEquiv L e) = bit (x e) := by simp [wordEquiv,Equiv.arrowCongr]
@[simp] theorem labels_apply (a : TVertex L → ZMod 2) (v : TVertex L) :
    labels L a (siteEquiv L v) = bit (a v) := by simp [labels,Equiv.arrowCongr]

private theorem succ_eq (a : Fin L) : succMod a = a+1 := by
  cases L with
  | zero => exact Fin.elim0 a
  | succ n => apply Fin.ext; simp [succMod,Fin.val_add,Fin.val_one, Nat.add_mod_mod]

@[simp] theorem vertex_east (x y : Fin L) : siteEquiv L (succMod x,y)=siteEquiv L (x,y)+dx L := by
  simp [siteEquiv,dx,succ_eq]
@[simp] theorem vertex_north (x y : Fin L) : siteEquiv L (x,succMod y)=siteEquiv L (x,y)+dy L := by
  simp [siteEquiv,dy,succ_eq]

omit [NeZero L] in
private theorem next_ne (hL : 3 ≤ L) (a : Fin L) : succMod a ≠ a := by
  intro h
  have v := congrArg Fin.val h
  change (a.val+1)%L = a.val at v
  by_cases lt : a.val+1 < L
  · rw [Nat.mod_eq_of_lt lt] at v; omega
  · rw [show a.val+1=L by omega, Nat.mod_self] at v; omega

private theorem face_eval (hL : 3 ≤ L) (x : TEdge L → ZMod 2) (i j : Fin L) :
    faceBits x (i,j) = x (i,j,0) + x (i,succMod j,0) + x (i,j,1) + x (succMod i,j,1) := by
  classical
  let S : Finset (TEdge L) := {(i,j,0),(i,succMod j,0),(i,j,1),(succMod i,j,1)}
  have form (e : TEdge L) : faceVec (i,j) e * x e = if e ∈ S then x e else 0 := by
    simp only [faceVec,S,Finset.mem_insert,Finset.mem_singleton]
    split <;> simp_all
  unfold faceBits dot
  simp_rw [form]
  rw [← Finset.sum_filter]
  have hf : Finset.univ.filter (fun e => e ∈ S) = S := by ext; simp
  rw [hf]
  simp [S,next_ne hL i,next_ne hL j, Ne.symm (next_ne hL i),Ne.symm (next_ne hL j), add_assoc]

theorem faceBits_face (hL : 3 ≤ L) (x : TEdge L → ZMod 2) (f : TVertex L) :
    bit (faceBits x f) = face (wordEquiv L x) (siteEquiv L f) := by
  obtain ⟨i,j⟩ := f
  rw [face_eval hL]
  unfold face
  rw [←vertex_east,←vertex_north]
  have h (a b : Fin L) (d : Fin 2) :
      wordEquiv L x (decide (d = 0), siteEquiv L (a,b)) = bit (x (a,b,d)) := word_apply x (a,b,d)
  have horiz (a b : Fin L) : wordEquiv L x (true, siteEquiv L (a,b)) = bit (x (a,b,0)) := h a b 0
  have vert (a b : Fin L) : wordEquiv L x (false, siteEquiv L (a,b)) = bit (x (a,b,1)) := h a b 1
  simp only [horiz,vert,bit_add]
  simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

private theorem endpoints_ne {L : ℕ} (hL : 3 ≤ L) (e : TEdge L) : e.src ≠ e.tgt := by
  intro h
  unfold TEdge.tgt at h
  split at h
  · exact next_ne hL e.1 (congrArg Prod.fst h).symm
  · exact next_ne hL e.2.1 (congrArg Prod.snd h).symm

theorem incidence_cut {L : ℕ} (hL : 3 ≤ L) (a : TVertex L → ZMod 2) :
    (incidence L).transpose.mulVec a = cutOfLabels a := by
  classical
  funext e
  have ne := endpoints_ne hL e
  unfold Matrix.mulVec dotProduct
  have row (v : TVertex L) : (incidence L).transpose e v * a v =
      (if v = e.src then a v else 0) + (if v = e.tgt then a v else 0) := by
    by_cases h : v = e.src <;> by_cases j : v = e.tgt <;> simp_all [Matrix.transpose_apply,incidence,IsEndpoint]
  simp_rw [row]
  simp [Finset.sum_add_distrib, cutOfLabels]

theorem cut_member_iff {L : ℕ} (hL : 3 ≤ L) (c : TEdge L → ZMod 2) :
    c ∈ cutSpace L ↔ ∃ a, cutOfLabels a = c := by
  change (∃ a, (incidence L).transpose.mulVec a = c) ↔ _
  simp_rw [incidence_cut hL]


@[simp] theorem word_cut (a : TVertex L → ZMod 2) :
    wordEquiv L (cutOfLabels a) = cut (labels L a) := by
  ext e
  obtain ⟨⟨i,j,d⟩,rfl⟩ := (edgeEquiv L).surjective e
  rw [word_apply]
  rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) d with rfl | rfl <;>
    simp [cutOfLabels,TEdge.src,TEdge.tgt,cut,edgeEquiv,←vertex_east,←vertex_north, bit_add]

theorem cuts_iff (hL : 3 ≤ L) (x : TEdge L → ZMod 2) :
    x ∈ cutWords L ↔ wordEquiv L x ∈ cuts L := by
  simp only [cutWords,Finset.mem_filter,Finset.mem_univ,true_and,cut_member_iff hL,cuts,Finset.mem_image]
  constructor
  · rintro ⟨a,rfl⟩; exact ⟨labels L a,(word_cut a).symm⟩
  · rintro ⟨b,h⟩; obtain ⟨a,rfl⟩ := (labels L).surjective b
    exact ⟨a,(wordEquiv L).injective ((word_cut a).trans h)⟩

private theorem chi_add (a b : ZMod 2) : chi (a+b)=chi a*chi b := by
  rcases (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) a with rfl | rfl <;>
    rcases (by decide : ∀ b : ZMod 2, b=0 ∨ b=1) b with rfl | rfl <;> norm_num [chi] <;> decide

theorem char_dot (x y : TEdge L → ZMod 2) :
    character (wordEquiv L x) (wordEquiv L y) = chi (dot x y) := by
  classical
  have hb (a b : ZMod 2) : binarySign (bit a) (bit b) = chi (a*b) := by
    rcases (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) a with rfl | rfl <;>
      rcases (by decide : ∀ b : ZMod 2, b=0 ∨ b=1) b with rfl | rfl <;> norm_num [binarySign,chi]
  have hs (S : Finset (TEdge L)) : (∏ i ∈ S, chi (x i*y i)) = chi (∑ i ∈ S, x i*y i) := by
    induction S using Finset.induction_on with
    | empty => simp [chi]
    | insert n S hn ih => simp [hn,ih,chi_add]
  unfold character dot
  rw [← (edgeEquiv L).prod_comp]
  simp_rw [word_apply,hb]
  exact hs _

theorem cycles_iff (hL : 3 ≤ L) (x : TEdge L → ZMod 2) :
    x ∈ cycleWords L ↔ wordEquiv L x ∈ cycles L := by
  classical
  simp only [cycleWords,cycles,Finset.mem_filter,Finset.mem_univ,true_and]
  change (incidence L).mulVec x = 0 ↔ _
  have identity (a : TVertex L → ZMod 2) :
      character (wordEquiv L x) (cut (labels L a)) = chi (a ⬝ᵥ (incidence L).mulVec x) := by
    rw [←word_cut,char_dot,←incidence_cut hL]
    congr 1
    change x ⬝ᵥ (incidence L).transpose.mulVec a = _
    rw [dotProduct_comm,Matrix.mulVec_transpose,←Matrix.dotProduct_mulVec]
  constructor
  · intro hx b; obtain ⟨a,rfl⟩ := (labels L).surjective b
    simp [identity,hx,chi]
  · intro h; funext i
    have g := h (labels L (Pi.single i 1))
    rw [identity,single_dotProduct,one_mul] at g
    change (incidence L).mulVec x i = 0
    by_contra hn
    norm_num [chi,hn] at g

end
end HiddenCodeSampling.NativeTorus

end

section
-- MeanGapTransfer

namespace HiddenCodeSampling.MeanGapTransfer
open PeakedCircuits PeakedCircuits.Torus HiddenCodeSampling.NativeTorus
noncomputable section

/-- The published relabeling preserves the Hamming weight of a raw edge word. -/
theorem weight_word {L : ℕ} [NeZero L] (z : TEdge L → ZMod 2) :
    Decoding.weight (wordEquiv L z) = wt z := by
  classical
  unfold Decoding.weight
  rw [← Equiv.sum_comp (edgeEquiv L)]
  simp only [word_apply]
  have entry (e : TEdge L) : (if bit (z e) then 1 else 0 : ℕ) = if z e ≠ 0 then 1 else 0 := by
    rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (z e) with he | he <;> simp [he]
  simp only [entry,wt,Finset.card_eq_sum_ones,Finset.sum_filter]

/-- The original Fourier moment is the native circuit's raw parity expectation. -/
theorem coherent_moment {L : ℕ} [NeZero L] (gs : List (Gate L)) (α : TEdge L → ℝ)
    (θ : Sym2 (TEdge L) → ℝ) (z : TEdge L → ZMod 2)
    (born : ∀ x, coherentLaw α θ x = ‖circuit gs (input L) (wordEquiv L x)‖^2) :
    cohMean α θ z = ∑ x, character (wordEquiv L z) x * ‖circuit gs (input L) x‖^2 := by
  unfold cohMean
  rw [← Equiv.sum_comp (wordEquiv L)]
  simp only [char_dot,born]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Transfer the canonical square-torus mean gap to the probability laws of Theorem 4.3.
The finite theorem uses the actual check weight as its cutoff. -/
theorem gap (W : ℕ)
    (physics : ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ (ε : ℝ), 0 < ε →
      ∀ (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ), AngleConditions ε α θ →
      ∃ (α' : Edge L → ℝ) (θ' : Fault L → ℝ),
        (∀ e, |α' e| ≤ 2*ε) ∧
        (∀ p q, Fault.doubleZ p q ∈ layout L → θ' (.doubleZ p q) ∈ Set.Icc ε (2*ε)) ∧
        (∀ x, coherentLaw α θ x = ‖circuit (nativeCircuit α' θ') (input L) (wordEquiv L x)‖^2) ∧
        ∀ z ∈ cycleWords L, pauliMean α θ z = pauliFactors (wordEquiv L z) (nativeCircuit α' θ')) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ L : ℕ, 3 ≤ L → ∀ (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ), AngleConditions ε α θ →
        ∀ z : TEdge L → ZMod 2, InSW W z → wt z < 2 * L ^ 2 →
          ε ^ 2 / 4 ≤ pauliMean α θ z - cohMean α θ z := by
  classical
  refine ⟨1/(2*(1+108*(W:ℝ))^2), by positivity, ?_⟩
  intro ε pos he L hL α θ angles z hz proper
  letI : NeZero L := ⟨by omega⟩
  letI : Fact (1<L) := ⟨by omega⟩
  obtain ⟨α',θ',ha,ht,born,pauli⟩ := physics L hL ε pos α θ angles
  obtain ⟨cycle,lo,hi⟩ := hz
  have cz : z ∈ cycleWords L := by simpa [cycleWords] using cycle
  have native_cycle := (cycles_iff hL z).mp cz
  have radius : ε ≤ 1/(2*(1+108*(wt z:ℝ))^2) := by
    apply he.trans
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have h := canonical_square_torus_meantest (wt z) proper (wordEquiv L z) native_cycle
    (by simpa only [weight_word] using lo) (by rw [weight_word]) α' θ' ε pos radius ha ht
  change ε^2/4 ≤ pauliFactors (wordEquiv L z) (nativeCircuit α' θ') -
    ∑ x, character (wordEquiv L z) x * ‖circuit (nativeCircuit α' θ') (input L) x‖^2 at h
  rw [pauli z cz,coherent_moment _ α θ z born]
  exact h

end
end HiddenCodeSampling.MeanGapTransfer

end

section
-- TorusLayout

namespace HiddenCodeSampling.NativeTorus

open PeakedCircuits.Torus
noncomputable section
open scoped Classical
variable {L : ℕ} [NeZero L]

@[simp] theorem edge_h (a b : Fin L) : edgeEquiv L (a,b,0) = (true, siteEquiv L (a,b)) := rfl
@[simp] theorem edge_v (a b : Fin L) : edgeEquiv L (a,b,1) = (false, siteEquiv L (a,b)) := rfl

def Star (u : Site L) (e : Edge L) : Prop :=
  e=(true,u) ∨ e=(false,u) ∨ e=(true,u-dx L) ∨ e=(false,u-dy L)
def Boundary (u : Site L) (e : Edge L) : Prop :=
  e=(true,u) ∨ e=(true,u+dy L) ∨ e=(false,u) ∨ e=(false,u+dx L)

theorem endpoint_star (v : TVertex L) (e : TEdge L) :
    IsEndpoint v e ↔ Star (siteEquiv L v) (edgeEquiv L e) := by
  obtain ⟨i,j,d⟩ := e
  rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) d with rfl | rfl <;>
    simp [IsEndpoint,TEdge.src,TEdge.tgt,Star,eq_sub_iff_add_eq,←vertex_east,←vertex_north,eq_comm]

theorem boundary_iff (v : TVertex L) (e : TEdge L) :
    faceVec v e = 1 ↔ Boundary (siteEquiv L v) (edgeEquiv L e) := by
  obtain ⟨i,j⟩ := v
  have t (r : TEdge L) : (edgeEquiv L e = edgeEquiv L r) ↔ e = r := (edgeEquiv L).injective.eq_iff
  unfold Boundary
  rw [←vertex_east,←vertex_north,←edge_h,←edge_h,←edge_v,←edge_v,t,t,t,t]
  simp [faceVec] <;> tauto

/-- The gate label of a local fault, forgetting the orientation of a two-edge interaction. -/
def faultLabel {L : ℕ} : Fault L → Edge L ⊕ Sym2 (Edge L)
  | .singleZ e => .inl e
  | .doubleZ e f => .inr s(e,f)

/-- Two local representatives connected by a shared vertex or face correspond to one native gate. -/
def Admissible {L : ℕ} (a b : Edge L) : Prop :=
  a≠b ∧ ((∃ u, Star u a ∧ Star u b) ∨ (∃ u, Boundary u a ∧ Boundary u b))

theorem gatePair_admissible (a b : TEdge L) :
    IsGatePair s(a,b) ↔ Admissible (edgeEquiv L a) (edgeEquiv L b) := by
  unfold IsGatePair Admissible
  simp only [Sym2.mk_isDiag_iff,(edgeEquiv L).injective.eq_iff,Sym2.forall_mem_pair]
  simp_rw [endpoint_star,boundary_iff]
  constructor <;> rintro ⟨h,⟨u,ha,hb⟩|⟨u,ha,hb⟩⟩
  · exact ⟨(edgeEquiv L).injective.ne h,Or.inl ⟨_,ha,hb⟩⟩
  · exact ⟨(edgeEquiv L).injective.ne h,Or.inr ⟨_,ha,hb⟩⟩
  · obtain ⟨v,rfl⟩ := (siteEquiv L).surjective u; exact ⟨fun eq => h (congrArg (edgeEquiv L) eq),Or.inl ⟨_,ha,hb⟩⟩
  · obtain ⟨v,rfl⟩ := (siteEquiv L).surjective u; exact ⟨fun eq => h (congrArg (edgeEquiv L) eq),Or.inr ⟨_,ha,hb⟩⟩

private theorem valid_double (hL : 3 ≤ L) (u : Site L) (j : SlotKind) {a b : Edge L}
    (h : allFault u j = .doubleZ a b) : Admissible a b := by
  haveI : Fact (1 < L) := ⟨by omega⟩
  have nx : dx L ≠ 0 := by simp [dx,Prod.ext_iff]
  have ny : dy L ≠ 0 := by simp [dy,Prod.ext_iff]
  cases j with
  | inl i =>
    fin_cases i <;> simp [allFault,slotFault] at h
    all_goals rcases h with ⟨rfl,rfl⟩
    all_goals refine ⟨?_, Or.inl ⟨u,?_,?_⟩⟩ <;> simp [Star,spoke,nx,ny] <;> simp_all [eq_sub_iff_add_eq]
  | inr d =>
    cases d <;> simp [allFault] at h <;> rcases h with ⟨rfl,rfl⟩
    all_goals refine ⟨?_, Or.inr ⟨u,?_,?_⟩⟩ <;> simp [Boundary,nx,ny]

private theorem realize (a b : Edge L) (h : Admissible a b) :
    ∃ (u : Site L) (j : SlotKind), faultLabel (allFault u j) = .inr s(a,b) := by
  obtain ⟨ne,⟨u,ha,hb⟩|⟨u,ha,hb⟩⟩ := h
  · rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;> try contradiction
    all_goals first
      | (refine ⟨u, (.inl 2), ?_⟩; solve | simp [faultLabel, allFault, slotFault, spoke, Sym2.eq_iff, add_comm, add_assoc, add_left_comm])
      | (refine ⟨u, (.inl 3), ?_⟩; solve | simp [faultLabel, allFault, slotFault, spoke, Sym2.eq_iff, add_comm, add_assoc, add_left_comm])
      | (refine ⟨u, (.inl 4), ?_⟩; solve | simp [faultLabel, allFault, slotFault, spoke, Sym2.eq_iff, add_comm, add_assoc, add_left_comm])
      | (refine ⟨u, (.inl 5), ?_⟩; solve | simp [faultLabel, allFault, slotFault, spoke, Sym2.eq_iff, add_comm, add_assoc, add_left_comm])
      | (refine ⟨u, (.inl 6), ?_⟩; solve | simp [faultLabel, allFault, slotFault, spoke, Sym2.eq_iff, add_comm, add_assoc, add_left_comm])
      | (refine ⟨u, (.inl 7), ?_⟩; solve | simp [faultLabel, allFault, slotFault, spoke, Sym2.eq_iff, add_comm, add_assoc, add_left_comm])
  · rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;> try contradiction
    all_goals first
      | (refine ⟨u, (.inr true), ?_⟩; solve | simp [faultLabel, allFault, slotFault, spoke, Sym2.eq_iff, add_comm, add_assoc, add_left_comm])
      | (refine ⟨u, (.inr false), ?_⟩; solve | simp [faultLabel, allFault, slotFault, spoke, Sym2.eq_iff, add_comm, add_assoc, add_left_comm])
      | (refine ⟨u, (.inl 2), ?_⟩; solve | simp [faultLabel, allFault, slotFault, spoke, Sym2.eq_iff, add_comm, add_assoc, add_left_comm])
      | (refine ⟨u+dx L, (.inl 5), ?_⟩; solve | simp [faultLabel, allFault, slotFault, spoke, Sym2.eq_iff, add_comm, add_assoc, add_left_comm])
      | (refine ⟨u+dy L, (.inl 4), ?_⟩; solve | simp [faultLabel, allFault, slotFault, spoke, Sym2.eq_iff, add_comm, add_assoc, add_left_comm])
      | (refine ⟨u+dx L+dy L, (.inl 7), ?_⟩; solve | simp [faultLabel, allFault, slotFault, spoke, Sym2.eq_iff, add_comm, add_assoc, add_left_comm] <;> constructor <;> abel)

set_option maxHeartbeats 8000000 in
private theorem table_inj (hL : 3 ≤ L) (e : Edge L) (i j : Fin 9)
    (h : faultLabel (incidentFaults e i) = faultLabel (incidentFaults e j)) :
    incidentFaults e i = incidentFaults e j := by
  haveI : Fact (1 < L) := ⟨by omega⟩
  have two : (2 : ZMod L) ≠ 0 := by
    change ¬ ((2:ℕ) : ZMod L) = 0
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have diff (x : ZMod L) : x + 1 ≠ x - 1 := by
    intro eq; apply two; linear_combination eq
  obtain ⟨d,x,y⟩ := e
  cases d <;> fin_cases i <;> fin_cases j <;> first | rfl | skip
  all_goals simp [incidentFaults,faultLabel,slotFault,spoke,dx,dy,Sym2.eq_iff,
    Prod.ext_iff,diff,Ne.symm (diff x),Ne.symm (diff y)] at h ⊢
  all_goals first | assumption | simp [eq_sub_iff_add_eq] at h

private theorem label_inj (hL : 3 ≤ L) {g h : Fault L} (hg : g ∈ layout L) (hh : h ∈ layout L)
    (eq : faultLabel g = faultLabel h) : g = h := by
  obtain ⟨⟨u,i⟩,_,rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨⟨v,j⟩,_,rfl⟩ := Finset.mem_image.mp hh
  generalize he : allFault u i = g at eq ⊢
  generalize hf : allFault v j = h at eq ⊢
  cases g with
  | singleZ a => cases h <;> simpa [faultLabel] using eq
  | doubleZ a b =>
    cases h with
    | singleZ c => simp [faultLabel] at eq
    | doubleZ c d =>
      have same : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by simpa [faultLabel,Sym2.eq_iff] using eq
      have ta : touchesEdge a (allFault u i) := by simp [he,touchesEdge]
      have tb : touchesEdge a (allFault v j) := by rcases same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [hf,touchesEdge]
      obtain ⟨p,hp⟩ := incident_fault_table u i a ta
      obtain ⟨q,hq⟩ := incident_fault_table v j a tb
      have h := table_inj hL a p q (by simpa only [hp,hq,he,hf] using eq)
      simpa only [hp,hq,he,hf] using h

private def nativeLabel (g : Fault L) : TEdge L ⊕ Sym2 (TEdge L) :=
  Sum.map (edgeEquiv L).symm (Sym2.map (edgeEquiv L).symm) (faultLabel g)

private theorem nativeLabel_inj (hL : 3≤L) {g h : Fault L} (hg : g∈layout L) (hh : h∈layout L)
    (eq : nativeLabel g = nativeLabel h) : g=h := by
  apply label_inj hL hg hh
  exact ((edgeEquiv L).symm.injective.sumMap (Sym2.map.injective (edgeEquiv L).symm.injective)) eq

private def good : TEdge L ⊕ Sym2 (TEdge L) → Prop
  | .inl _ => True
  | .inr p => p ∈ gatePairs L

private theorem label_good (hL : 3 ≤ L) {g : Fault L} (hg : g∈layout L) : good (nativeLabel g) := by
  obtain ⟨⟨u,j⟩,_,rfl⟩ := Finset.mem_image.mp hg
  cases h : allFault u j with
  | singleZ a => simp [h,nativeLabel,faultLabel,good]
  | doubleZ a b =>
    simp only [h,nativeLabel,faultLabel,Sum.map_inr,Sym2.map_mk,good,gatePairs,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [gatePair_admissible]
    simpa using valid_double hL u j h

private theorem label_exists (t : TEdge L ⊕ Sym2 (TEdge L)) (ht : good t) :
    ∃ g ∈ layout L, nativeLabel g = t := by
  cases t with
  | inl a =>
    obtain ⟨e,he⟩ : ∃ e, (edgeEquiv L).symm e = a := (edgeEquiv L).symm.surjective a
    refine ⟨.singleZ e,?_,by simpa [nativeLabel,faultLabel] using he⟩
    obtain ⟨d,u⟩ := e
    cases d
    · exact Finset.mem_image.mpr ⟨(u,.inl 1), Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨(u,.inl 0), Finset.mem_univ _,rfl⟩
  | inr p =>
    induction p using Sym2.inductionOn with
    | _ a b =>
      have adm := (gatePair_admissible a b).mp (Finset.mem_filter.mp ht).2
      obtain ⟨u,j,h⟩ := realize _ _ adm
      refine ⟨allFault u j, Finset.mem_image.mpr ⟨(u,j),Finset.mem_univ _,rfl⟩,?_⟩
      simp [nativeLabel,h]

private def subtypeSumEquiv : {r : TEdge L ⊕ Sym2 (TEdge L) // good r} ≃ (TEdge L ⊕ ↥(gatePairs L)) where
  toFun | ⟨.inl a,_⟩ => .inl a | ⟨.inr p,h⟩ => .inr ⟨p,h⟩
  invFun | .inl a => ⟨.inl a,trivial⟩ | .inr ⟨p,h⟩ => ⟨.inr p,h⟩
  left_inv := by rintro ⟨a|p,h⟩ <;> rfl
  right_inv := by rintro (a|⟨p,h⟩) <;> rfl

/-- The ordered faults in the physical layout correspond bijectively to native single edges and unordered supported pairs. -/
def layoutEquiv (hL : 3 ≤ L) : ↥(layout L) ≃ (TEdge L ⊕ ↥(gatePairs L)) :=
  let F : ↥(layout L) → {r : TEdge L ⊕ Sym2 (TEdge L) // good r} := fun f => ⟨nativeLabel f.1,label_good hL f.2⟩
  (Equiv.ofBijective F ⟨fun a b eq => Subtype.ext (nativeLabel_inj hL a.2 b.2 (congrArg Subtype.val eq)),by
    rintro ⟨r,hr⟩; obtain ⟨g,hg,h⟩ := label_exists r hr
    exact ⟨⟨g,hg⟩,Subtype.ext h⟩⟩).trans subtypeSumEquiv

private theorem decode_label (hL : 3 ≤ L) (r : TEdge L ⊕ ↥(gatePairs L)) :
    nativeLabel ((layoutEquiv hL).symm r).1 = (subtypeSumEquiv.symm r).1 := by
  have aux (x : ↥(layout L)) : (subtypeSumEquiv.symm (layoutEquiv hL x)).val = nativeLabel x.val := by
    change (subtypeSumEquiv.symm (subtypeSumEquiv ⟨nativeLabel x.val,label_good hL x.2⟩)).val = _
    rw [Equiv.symm_apply_apply]
  rw [←aux,Equiv.apply_symm_apply]

theorem layoutEquiv_single (hL : 3 ≤ L) (i : TEdge L) :
    ((layoutEquiv hL).symm (.inl i)).val = .singleZ (edgeEquiv L i) := by
  have h := decode_label hL (.inl i)
  generalize hf : ((layoutEquiv hL).symm (.inl i)).val = f at h ⊢
  cases f with
  | singleZ e => congr 1; apply (edgeEquiv L).symm.injective; simpa [nativeLabel,faultLabel,subtypeSumEquiv] using h
  | doubleZ a b => simp [nativeLabel,faultLabel,subtypeSumEquiv] at h

theorem layoutEquiv_pair (hL : 3 ≤ L) (s : ↥(gatePairs L)) :
    ∃ a b, s.val = s(a,b) ∧ ((layoutEquiv hL).symm (.inr s)).val = .doubleZ (edgeEquiv L a) (edgeEquiv L b) := by
  have h := decode_label hL (.inr s)
  generalize hf : ((layoutEquiv hL).symm (.inr s)).val = f at h ⊢
  cases f with
  | singleZ e => simp [nativeLabel,faultLabel,subtypeSumEquiv] at h
  | doubleZ a b =>
    refine ⟨(edgeEquiv L).symm a,(edgeEquiv L).symm b,?_,by simp⟩
    symm; simpa [nativeLabel,faultLabel,subtypeSumEquiv] using h

theorem word_single (a : TEdge L) :
    wordEquiv L (Pi.single a 1) = single (edgeEquiv L a) := by
  ext k
  obtain ⟨b,rfl⟩ := (edgeEquiv L).surjective k
  by_cases h : a=b
  · subst b; simp [single]
  · simp [single,Pi.single_eq_of_ne (Ne.symm h),Ne.symm h,(edgeEquiv L).injective.ne (Ne.symm h)]

theorem pair_mask (hL : 3 ≤ L) (s : ↥(gatePairs L)) :
    wordEquiv L (pairVec s.val) = ((layoutEquiv hL).symm (.inr s)).val.mask := by
  obtain ⟨a,b,hab,hf⟩ := layoutEquiv_pair hL s
  have ne : a≠b := by
    have g := (Finset.mem_filter.mp s.2).2.1
    rwa [hab,Sym2.mk_isDiag_iff] at g
  ext k; obtain ⟨p,rfl⟩ := (edgeEquiv L).surjective k
  rw [word_apply,hf,hab]
  by_cases ha : p=a <;> by_cases hb : p=b <;> simp_all [pairVec,Fault.mask,PeakedCircuits.Decoding.addMask,single]

theorem attached_iff (hL : 3 ≤ L) (full : List (Fault L)) (hf : full.toFinset = layout L)
    (x : TEdge L) (s : ↥(gatePairs L)) :
    ((layoutEquiv hL).symm (.inr s)).val ∈ attachedPairs full (edgeEquiv L x) ↔ x ∈ s.val := by
  obtain ⟨a,b,hs,hh⟩ := layoutEquiv_pair hL s
  have hm := ((layoutEquiv hL).symm (.inr s)).property
  rw [hh] at hm
  simp [attachedPairs,hf,hh,hs,hm]

end
end HiddenCodeSampling.NativeTorus

end

section
-- PhysicalPhase

namespace HiddenCodeSampling.PhysicalPhase
open scoped BigOperators
open Classical
noncomputable section

private theorem binary (x : ZMod 2) : x = 0 ∨ x = 1 := by
  let t : Fin 2 := x
  have ht : t.val < 2 := t.isLt
  by_cases h : t.val=0
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (by change t.val=1; omega))

private theorem pair_dot {L : ℕ} (a b : TEdge L) (ne : a ≠ b) (v : TEdge L → ZMod 2) :
    dot (pairVec s(a,b)) v = v a + v b := by
  have h : pairVec s(a,b) = Pi.single a 1 + Pi.single b 1 := by
    funext j
    by_cases ha : j=a <;> by_cases hb : j=b <;> simp_all [pairVec,Sym2.mem_iff,Pi.single_apply]
  change pairVec s(a,b) ⬝ᵥ v = _
  rw [h,add_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul]

private theorem pair_indicator {L : ℕ} (s : Sym2 (TEdge L)) (hs : s ∈ gatePairs L)
    (v : TEdge L → ZMod 2) :
    4 * ind (∀ e ∈ s, v e=1) =
      1 - (∑ e ∈ s.toFinset, chi (v e)) + chi (dot (pairVec s) v) := by
  induction s using Sym2.inductionOn with
  | _ a b =>
    have ne : a ≠ b := by simpa using (Finset.mem_filter.mp hs).2.1
    rw [pair_dot a b ne,Sym2.toFinset_mk_eq,Finset.sum_pair ne]
    have iff : (∀ e ∈ s(a,b), v e=1) ↔ (v a = 1 ∧ v b = 1) := by simp
    rw [propext iff]
    rcases binary (v a) with ha | ha <;> rcases binary (v b) with hb | hb <;>
      rw [ha,hb] <;> norm_num [ind,chi]
    rw [if_pos (show (2 : ZMod 2) = 0 by decide)]
    norm_num

private theorem pair_to_single {L : ℕ} (θ : Sym2 (TEdge L) → ℝ) (v : TEdge L → ZMod 2) :
    (∑ s ∈ gatePairs L, θ s / 4 * ∑ e ∈ s.toFinset, chi (v e)) =
      ∑ e, ((1/4:ℝ) * ∑ s ∈ (gatePairs L).filter (fun s => e ∈ s), θ s) * chi (v e) := by
  have row (s : Sym2 (TEdge L)) :
      θ s / 4 * (∑ e ∈ s.toFinset, chi (v e)) =
        ∑ e, (if e ∈ s then θ s/4 * chi (v e) else 0) := by
    rw [←Finset.sum_filter,Finset.mul_sum]
    congr 1
    ext e
    simp
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_filter,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : e ∈ s <;> simp [h] <;> ring_nf <;> simp

/-- The diagonal phase equals a constant plus the parity phases for compiled local Z and ZZ gates. -/
theorem compile_phase {L : ℕ} (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ)
    (v : TEdge L → ZMod 2) :
    circuitPhase α θ v = (∑ s ∈ gatePairs L, θ s/4) +
      (∑ e, betaAngle α θ e * chi (v e)) +
      (∑ s ∈ gatePairs L, gammaAngle θ s * chi (dot (pairVec s) v)) := by
  have pair (s) (hs : s ∈ gatePairs L) : θ s * ind (∀ e ∈ s, v e = 1) =
      θ s/4 - θ s/4 * (∑ e ∈ s.toFinset, chi (v e)) +
        θ s/4 * chi (dot (pairVec s) v) := by
    linear_combination (norm := ring) θ s/4 * (pair_indicator s hs v)
  unfold circuitPhase betaAngle gammaAngle
  rw [Finset.sum_congr rfl pair]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,sub_mul,Finset.sum_sub_distrib]
  rw [pair_to_single]
  ring

end
end HiddenCodeSampling.PhysicalPhase

end

section
-- PhysicalProposals

namespace HiddenCodeSampling.PhysicalProposals
open scoped BigOperators
open Classical
noncomputable section

/-- Summing over all subsets of independent fault locations gives total mass one. -/
private theorem independent_choices {A : Type} [DecidableEq A] (s : Finset A) (a : A → ℝ) :
    (∑ t ∈ s.powerset, ∏ i ∈ s, if i ∈ t then Real.sin (a i)^2 else Real.cos (a i)^2) = 1 := by
  classical
  calc
    _ = ∑ t ∈ s.powerset, (∏ i ∈ t, Real.sin (a i)^2) *
        ∏ i ∈ s \ t, Real.cos (a i)^2 := by
      apply Finset.sum_congr rfl
      intro t ht
      have sub := Finset.mem_powerset.mp ht
      rw [← Finset.prod_sdiff sub, mul_comm]
      congr 1
      · apply Finset.prod_congr rfl; intro i hi; simp [hi]
      · apply Finset.prod_congr rfl; intro i hi; simp [(Finset.mem_sdiff.mp hi).2]
    _ = ∏ i ∈ s, (Real.sin (a i)^2 + Real.cos (a i)^2) := (Finset.prod_add _ _ _).symm
    _ = _ := by simp

theorem raw_nonnegative {L : ℕ} (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) (x : TEdge L → ZMod 2) :
    0 ≤ pauliLaw α θ x := by
  unfold pauliLaw
  apply Finset.sum_nonneg
  intro F₁ _
  apply Finset.sum_nonneg
  intro F₂ _
  apply div_nonneg
  · apply mul_nonneg
    · unfold faultWeight
      apply mul_nonneg <;> apply Finset.prod_nonneg <;> intro i hi <;> split <;> positivity
    · unfold ind; split <;> norm_num
  · positivity

theorem raw_total {L : ℕ} (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) :
    ∑ x, pauliLaw α θ x = 1 := by
  classical
  have hc : (0 : TEdge L → ZMod 2) ∈ cutWords L := by simp [cutWords]
  have pos : ((cutWords L).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,hc⟩)).ne'
  have translated (F₁ F₂) : (∑ x : TEdge L → ZMod 2, ind (x - faultVec F₁ F₂ ∈ cutSpace L)) =
      ((cutWords L).card : ℝ) := by
    let d := faultVec F₁ F₂
    have H := Equiv.sum_comp (Equiv.addRight (-d)) (fun x : TEdge L → ZMod 2 => ind (x ∈ cutSpace L))
    change (∑ x, ind (x + -d ∈ cutSpace L)) = _ at H
    simpa [sub_eq_add_neg, d,ind,Finset.sum_boole,cutWords] using H
  unfold pauliLaw
  rw [Finset.sum_comm]
  calc
    _ = ∑ F₁ ∈ (Finset.univ : Finset (TEdge L)).powerset, ∑ F₂ ∈ (gatePairs L).powerset,
        faultWeight α θ F₁ F₂ := by
      apply Finset.sum_congr rfl
      intro F₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro F₂ _
      rw [←Finset.sum_div,←Finset.mul_sum,translated]
      field_simp
    _ = _ := by
      simp only [faultWeight,← Finset.mul_sum,independent_choices,mul_one]

private theorem iid_marginal {X J : Type} [Fintype X] [Fintype J] [DecidableEq J]
    (p : X → ℝ) (norm : ∑ x, p x = 1) (f : X → ℝ) (i : J) :
    (∑ u : J → X, (∏ j, p (u j)) * f (u i)) = ∑ x, p x * f x := by
  classical
  let row (j : J) (x : X) := p x * (if j = i then f x else 1)
  have ex (u : J → X) : (∏ j, row j (u j)) = (∏ j, p (u j)) * f (u i) := by
    unfold row
    rw [Finset.prod_mul_distrib]
    simp
  simp_rw [←ex]
  rw [← Fintype.prod_sum]
  have rowSum (j : J) : (∑ x, row j x) = if j=i then ∑ x, p x * f x else 1 := by
    by_cases h : j=i <;> simp [h,row,norm]
  simp_rw [rowSum]
  simp

/-- A batch chosen with arbitrary repetitions from a pool cannot pass when every
pool point fails a common necessary test. -/
theorem pool_union_bound {L : ℕ} (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) (W T : ℕ)
    (τ : ℝ) (bad : (TEdge L → ZMod 2) → Prop)
    (witness : ∀ (pool : Fin T → TEdge L → ZMod 2) (l : List (Fin T)),
      l ≠ [] → MeanTestSW α θ W τ (l.map pool) → ∃ j, bad (pool j)) :
    poolPassProb α θ W τ T ≤ (T : ℝ) * ∑ x, pauliLaw α θ x * ind (bad x) := by
  classical
  have hind (x : TEdge L → ZMod 2) : 0 ≤ ind (bad x) := by unfold ind; split <;> norm_num
  have point (pool : Fin T → TEdge L → ZMod 2) :
      ind (∃ l : List (Fin T), l ≠ [] ∧ MeanTestSW α θ W τ (l.map pool)) ≤
        ∑ j : Fin T, ind (bad (pool j)) := by
    by_cases h : ∃ l : List (Fin T), l ≠ [] ∧ MeanTestSW α θ W τ (l.map pool)
    · obtain ⟨l,hl,hr⟩ := h
      obtain ⟨j,hj⟩ := witness pool l hl hr
      have le := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => ind (bad (pool i)))
        (fun i _ => hind (pool i)) (Finset.mem_univ j)
      simpa [ind,hj,show ∃ l : List (Fin T), l ≠ [] ∧ MeanTestSW α θ W τ (l.map pool) from ⟨l,hl,hr⟩] using le
    · rw [show ind (∃ l : List (Fin T), l ≠ [] ∧ MeanTestSW α θ W τ (l.map pool))=0 by simp [ind,h]]
      exact Finset.sum_nonneg fun j _ => hind _
  unfold poolPassProb
  calc
    _ ≤ ∑ pool : Fin T → TEdge L → ZMod 2, (∏ i, pauliLaw α θ (pool i)) *
        ∑ j : Fin T, ind (bad (pool j)) := by
      apply Finset.sum_le_sum
      intro pool _
      exact mul_le_mul_of_nonneg_left (point pool) (Finset.prod_nonneg fun _ _ => raw_nonnegative α θ _)
    _ = _ := by
      conv_lhs => simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        _ = ∑ _j : Fin T, ∑ x, pauliLaw α θ x * ind (bad x) :=
          Finset.sum_congr rfl fun j _ => iid_marginal _ (raw_total α θ) (fun x => ind (bad x)) j
        _ = _ := by simp
end
end HiddenCodeSampling.PhysicalProposals

namespace HiddenCodeSampling.PhysicalProposals
open scoped BigOperators
open Classical
noncomputable section

/-- Cut-invariant observables have the same expectation when the uniform
initial cut is removed. -/
theorem remove_cut {L : ℕ} (f : (TEdge L → ZMod 2) → ℝ)
    (inv : ∀ c ∈ cutSpace L, ∀ x, f (c+x) = f x)
    (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) :
    (∑ x, pauliLaw α θ x * f x) =
      ∑ F₁ ∈ (Finset.univ : Finset (TEdge L)).powerset, ∑ F₂ ∈ (gatePairs L).powerset,
        faultWeight α θ F₁ F₂ * f (faultVec F₁ F₂) := by
  classical
  have hc : (0 : TEdge L → ZMod 2) ∈ cutWords L := by simp [cutWords]
  have pos : ((cutWords L).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,hc⟩)).ne'
  unfold pauliLaw
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro F₁ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro F₂ _
  let a := faultWeight α θ F₁ F₂
  let d := faultVec F₁ F₂
  let K : ℝ := (cutWords L).card
  change (∑ x, a * ind (x-d ∈ cutSpace L)/K * f x) = a * f d
  rw [← Equiv.sum_comp (Equiv.addRight d)]
  have row (c : TEdge L → ZMod 2) :
      a * ind ((Equiv.addRight d c)-d ∈ cutSpace L)/K * f (Equiv.addRight d c) =
        if c ∈ cutWords L then a/K * f d else 0 := by
    change a * ind (c+d-d ∈ cutSpace L)/K * f (c+d) = _
    by_cases h : c ∈ cutSpace L <;> simp [h,cutWords,ind,inv]
  simp_rw [row]
  rw [←Finset.sum_filter]
  simp [K,pos]
  field_simp [pos]

end
end HiddenCodeSampling.PhysicalProposals

end

section
-- PhysicalCoins

namespace HiddenCodeSampling.PhysicalCoins
open scoped BigOperators
noncomputable section
structure Coin (G : Type) where
  mask : G
  angle : ℝ
variable {G : Type} [AddCommGroup G]

/-- Expectation over the Pauli coins, starting at the raw X-readout word `x`. -/
def coinMean (f : G → ℝ) : List (Coin G) → G → ℝ
  | [], x => f x
  | g :: gs, x => Real.cos g.angle ^ 2 * coinMean f gs x +
      Real.sin g.angle ^ 2 * coinMean f gs (HAdd.hAdd g.mask x)

private theorem cos_sin (x : ℝ) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := by
  linarith [Real.sin_sq_add_cos_sq x]

private theorem commute (a b x : G) :
    HAdd.hAdd a (HAdd.hAdd b x) = HAdd.hAdd b (HAdd.hAdd a x) := by
  exact add_left_comm _ _ _

private theorem coinMean_lip (f : G → ℝ) (a : G) (d : ℝ)
    (h : ∀ x, |f (HAdd.hAdd a x) - f x| ≤ d) (gs : List (Coin G)) (x : G) :
    |coinMean f gs (HAdd.hAdd a x) - coinMean f gs x| ≤ d := by
  induction gs generalizing x with
  | nil => exact h x
  | cons g gs ih =>
    simp only [coinMean, commute g.mask a x]
    rw [show ∀ c s u v y z : ℝ, c*u+s*v-(c*y+s*z)=c*(u-y)+s*(v-z) by intros;ring]
    refine (abs_add_le ..).trans ?_
    simp only [abs_mul,abs_of_nonneg (sq_nonneg (Real.cos g.angle)),abs_of_nonneg (sq_nonneg (Real.sin g.angle))]
    calc _ ≤ Real.cos g.angle ^ 2 * d + Real.sin g.angle ^ 2 * d := by gcongr <;> apply ih
         _ = d := by rw [←add_mul,cos_sin,one_mul]

private theorem shifted_exp (x h : ℝ) (hx : |x|≤h) (hh : h≤1) :
    Real.exp x ≤ 1+x+h^2 := by
  have e := Real.abs_exp_sub_one_sub_id_le (x:=x) (hx.trans hh)
  have u : x^2≤h^2 := by simpa using (sq_le_sq₀ (abs_nonneg x) ((abs_nonneg x).trans hx)).mpr hx
  linarith [le_abs_self (Real.exp x-1-x)]

/-- Moment-generating function bound for independent Pauli coins. Gates may overlap arbitrarily. -/
theorem coin_mgf (f : G → ℝ) (gs : List (Coin G)) (t d : ℝ)
    (ht : 0≤t) (_hd : 0≤d) (htd : t*d≤1)
    (hlip : ∀ g∈gs, ∀ x, |f (HAdd.hAdd g.mask x)-f x|≤d) (x : G) :
    coinMean (fun y => Real.exp (t*f y)) gs x ≤
      Real.exp (t*coinMean f gs x + gs.length*(t*d)^2) := by
  induction gs generalizing x with
  | nil => simp [coinMean]
  | cons g gs ih =>
    let a := coinMean f gs x
    let b := coinMean f gs (HAdd.hAdd g.mask x)
    let c := Real.cos g.angle ^ 2
    let s := Real.sin g.angle ^ 2
    let m := c*a+s*b
    let K : ℝ := gs.length*(t*d)^2
    have hc : 0≤c := sq_nonneg _
    have hs : 0 ≤ s := sq_nonneg _
    have hcs : c+s=1 := cos_sin _
    have differ : |b-a|≤d := coinMean_lip f _ d (hlip g (by simp)) gs x
    have ca : |t*(a-m)|≤t*d := by
      have eq : a-m = -(s*(b-a)) := by dsimp [m];nlinarith only [congrArg (· * a) hcs]
      rw [eq,abs_mul,abs_neg,abs_mul,abs_of_nonneg ht,abs_of_nonneg hs]
      gcongr; exact (mul_le_mul_of_nonneg_right (show s ≤ 1 by linarith) (abs_nonneg _)).trans (by simpa using differ)
    have cb : |t*(b-m)|≤t*d := by
      have eq : b-m = c*(b-a) := by dsimp [m];nlinarith only [congrArg (· * b) hcs]
      rw [eq,abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg hc]
      gcongr; exact (mul_le_mul_of_nonneg_right (show c≤1 by linarith) (abs_nonneg _)).trans (by simpa using differ)
    have sum_bound : c*Real.exp (t*(a-m))+s*Real.exp (t*(b-m)) ≤ Real.exp ((t*d)^2) := by
      calc _ ≤ c*(1+t*(a-m)+(t*d)^2)+s*(1+t*(b-m)+(t*d)^2) := by
                  gcongr <;> apply shifted_exp <;> assumption
           _ = 1+(t*d)^2 := by
                calc _ = (c+s)*(1+(t*d)^2) + t*(c*a+s*b-(c+s)*m) := by ring
                     _ = _ := by rw [hcs]; simp [m]
           _ ≤ _ := Real.add_one_le_exp _ |> (by simpa [add_comm] using ·)
    have sub := fun x' => ih (fun j hj => hlip j (by simp [hj])) x'
    change c * _ + s * _ ≤ Real.exp (t*m + ((g::gs).length:ℝ)*(t*d)^2)
    calc _ ≤ c*Real.exp (t*a+K)+s*Real.exp (t*b+K) := by gcongr <;> apply sub
         _ = Real.exp (t*m+K)*(c*Real.exp (t*(a-m))+s*Real.exp (t*(b-m))) := by
              rw [mul_add]; simp only [←mul_left_comm c,←mul_left_comm s]
              have E y : Real.exp (t*y+K)=Real.exp (t*m+K)*Real.exp (t*(y-m)) := by rw [←Real.exp_add]; congr 1; ring
              rw [E a,E b]
         _ ≤ Real.exp (t*m+K)*Real.exp ((t*d)^2) := mul_le_mul_of_nonneg_left sum_bound (Real.exp_pos _).le
         _ = _ := by rw [←Real.exp_add];simp only [List.length_cons,Nat.cast_add,Nat.cast_one];dsimp [K];congr 1;ring

private theorem coinMean_mono {f h : G → ℝ} (fh : ∀ x, f x ≤ h x)
    (gs : List (Coin G)) (x : G) : coinMean f gs x ≤ coinMean h gs x := by
  induction gs generalizing x with
  | nil => exact fh x
  | cons g gs ih => simp only [coinMean];gcongr <;> apply ih

private theorem coinMean_mul (a : ℝ) (f : G → ℝ) (gs : List (Coin G)) (x : G) :
    coinMean (fun x => a*f x) gs x = a*coinMean f gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => simp only [coinMean,ih];ring


private theorem mean_append (f : G → ℝ) (gs hs : List (Coin G)) (x : G) :
    coinMean f (gs ++ hs) x = coinMean (coinMean f hs) gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, coinMean, ih]

private def weight {I : Type} [DecidableEq I] (s t : Finset I) (a : I → ℝ) : ℝ :=
  ∏ i ∈ s, if i ∈ t then Real.sin (a i)^2 else Real.cos (a i)^2

private theorem mean_sum {I : Type} [DecidableEq I] (mask : I → G) (a : I → ℝ)
    (f : G → ℝ) (l : List I) (nd : l.Nodup) (x : G) :
    coinMean f (l.map fun i => ⟨mask i,a i⟩) x =
      ∑ t ∈ l.toFinset.powerset, weight l.toFinset t a * f ((∑ i ∈ t, mask i) + x) := by
  classical
  induction l generalizing x with
  | nil => simp [coinMean,weight]
  | cons i l ih =>
    have ne : i ∉ l.toFinset := by simpa using (List.nodup_cons.mp nd).1
    have nd' := (List.nodup_cons.mp nd).2
    rw [List.map_cons,coinMean,List.toFinset_cons,Finset.sum_powerset_insert ne,
      ih nd',ih nd',Finset.mul_sum,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro t ht
      have h : i ∉ t := fun mem => ne ((Finset.mem_powerset.mp ht) mem)
      simp [weight,ne,h,mul_assoc]
    · apply Finset.sum_congr rfl
      intro t ht
      have h : i ∉ t := fun mem => ne ((Finset.mem_powerset.mp ht) mem)
      have rest : (∏ j ∈ l.toFinset,
            if j ∈ insert i t then Real.sin (a j)^2 else Real.cos (a j)^2) = weight l.toFinset t a := by
        apply Finset.prod_congr rfl
        intro j hj
        have d : j ≠ i := fun e => ne (e ▸ hj)
        simp [d]
      simp only [weight,Finset.prod_insert ne,Finset.mem_insert_self,if_true,
        Finset.sum_insert h,rest,mul_assoc]
      congr 2
      abel

theorem expectation_over_faults {L : ℕ} (f : (TEdge L → ZMod 2) → ℝ)
    (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) :
    let a := (Finset.univ : Finset (TEdge L)).toList.map
      (fun p => (⟨Pi.single p 1,betaAngle α θ p⟩ : Coin (TEdge L → ZMod 2)))
    let b := (gatePairs L).toList.map
      (fun s => (⟨pairVec s,gammaAngle θ s⟩ : Coin (TEdge L → ZMod 2)))
    coinMean f (a ++ b) 0 =
      ∑ F₁ ∈ (Finset.univ : Finset (TEdge L)).powerset, ∑ F₂ ∈ (gatePairs L).powerset,
        faultWeight α θ F₁ F₂ * f (faultVec F₁ F₂) := by
  classical
  dsimp only
  rw [mean_append,mean_sum _ _ _ _ (Finset.nodup_toList _),Finset.toList_toFinset]
  apply Finset.sum_congr rfl
  intro F₁ _
  rw [mean_sum _ _ _ _ (Finset.nodup_toList _),Finset.toList_toFinset,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F₂ _
  simp [weight,faultWeight,faultVec,add_comm,mul_assoc]

end
end HiddenCodeSampling.PhysicalCoins

end

section
-- PhysicalPauliMean

namespace HiddenCodeSampling.PhysicalPauli
open HiddenCodeSampling.PhysicalProposals HiddenCodeSampling.PhysicalCoins
open scoped BigOperators
open Classical
noncomputable section

private theorem chi_add (a b : ZMod 2) : chi (a+b) = chi a * chi b := by
  have binary (x : ZMod 2) : x = 0 ∨ x = 1 := by
    let t : Fin 2 := x
    have ht : t.val < 2 := t.isLt
    by_cases h : t.val=0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by change t.val=1; omega))
  rcases binary a with rfl | rfl <;> rcases binary b with rfl | rfl <;>
    norm_num [chi] <;> exact (show (2 : ZMod 2) = 0 by decide)

private theorem cycle_cut {L : ℕ} (z : TEdge L → ZMod 2) (hz : z ∈ cycleCode L)
    (c : TEdge L → ZMod 2) (hc : c ∈ cutSpace L) : dot z c = 0 := by
  obtain ⟨a,ha⟩ := hc
  change (incidence L).transpose.mulVec a = c at ha
  change (incidence L).mulVec z = 0 at hz
  change z ⬝ᵥ c = 0
  rw [dotProduct_comm,←ha,Matrix.mulVec_transpose,←Matrix.dotProduct_mulVec,hz]
  simp

private theorem coin_character {E : Type} [Fintype E] (gs : List (Coin (E → ZMod 2)))
    (z x : E → ZMod 2) :
    coinMean (fun y => chi (dot z y)) gs x =
      (gs.map fun g => if dot z g.mask = 0 then 1 else Real.cos (2*g.angle)).prod * chi (dot z x) := by
  induction gs generalizing x with
  | nil => simp [coinMean]
  | cons g gs ih =>
    rw [coinMean,ih,ih,List.map_cons,List.prod_cons]
    have H := Real.sin_sq_add_cos_sq g.angle
    change _ + Real.sin g.angle ^ 2 * (_ * chi (z ⬝ᵥ (g.mask + x))) = _
    rw [dotProduct_add,chi_add]
    change _ + Real.sin g.angle ^ 2 * (_ * (chi (dot z g.mask) * chi (dot z x))) = _
    generalize (gs.map fun k => if dot z k.mask = 0 then 1 else Real.cos (2*k.angle)).prod = A
    generalize chi (dot z x) = B
    by_cases h : dot z g.mask = 0
    · rw [if_pos h,h,show chi 0 = 1 by rfl]
      nlinarith only [congrArg (fun q : ℝ => q * (A*B)) H]
    · rw [if_neg h,show chi (dot z g.mask) = -1 by simp [chi,h],Real.cos_two_mul]
      nlinarith only [congrArg (fun q : ℝ => q * (A*B)) H]

theorem product_mean {L : ℕ} (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ)
    (z : TEdge L → ZMod 2) (hz : z ∈ cycleCode L) :
    pauliMean α θ z =
      (∏ p, if z p=0 then 1 else Real.cos (2*betaAngle α θ p)) *
      ∏ s ∈ gatePairs L, if dot z (pairVec s)=0 then 1 else Real.cos (2*gammaAngle θ s) := by
  have inv (c) (hc : c ∈ cutSpace L) (x : TEdge L → ZMod 2) :
      chi (dot z (c+x)) = chi (dot z x) := by
    change chi (z ⬝ᵥ (c+x)) = _
    rw [dotProduct_add]
    change chi (dot z c + _) = _
    rw [cycle_cut z hz c hc,zero_add]
    rfl
  unfold pauliMean
  rw [remove_cut (fun x => chi (dot z x)) inv,
    ←expectation_over_faults (fun x => chi (dot z x)) α θ,coin_character]
  have sg (p : TEdge L) : dot z (Pi.single p 1) = z p := by
    change z ⬝ᵥ Pi.single p 1 = _
    rw [dotProduct_single,mul_one]
  have z0 : chi (dot z 0) = 1 := by simp [dot,chi]
  simp [List.map_append,List.prod_append,List.map_map,Function.comp_def,sg,z0]

end
end HiddenCodeSampling.PhysicalPauli

end

section
-- PhysicalBorn

namespace HiddenCodeSampling.PhysicalBorn
open PeakedCircuits PeakedCircuits.Torus
open scoped BigOperators
noncomputable section

/-- The diagonal phase, with the global controlled-phase offset omitted. -/
def phase {L : ℕ} [NeZero L] (gs : List (Gate L)) (c : Word L) : ℝ :=
  (gs.map fun g => g.angle * character c g.op.mask).sum

private def fourier {L : ℕ} [NeZero L] (u : Word L → ℂ) (x : Word L) : ℂ :=
  ∑ c, u c * character c x

private theorem euler_sign (a t : ℝ) (ht : t^2=1) :
    (Real.cos a : ℂ) + Complex.I * (Real.sin a : ℂ) * t =
    Complex.exp ((↑(a*t) : ℂ)*Complex.I) := by
  rw [Complex.exp_mul_I]
  rcases sq_eq_one_iff.mp ht with rfl | rfl <;>
    simp <;> ring

private theorem rotated {L : ℕ} [NeZero L] (u : Word L → ℂ) (ψ : State L) (g : Gate L)
    (h : ∀ x, ψ x = fourier u x) (x : Word L) :
    rotate g ψ x = fourier (fun c => u c * Complex.exp ((↑(g.angle * character c g.op.mask) : ℂ)*Complex.I)) x := by
  change (Real.cos g.angle : ℂ)*ψ x + Complex.I*(Real.sin g.angle : ℂ)*ψ (Decoding.addMask g.op.mask x) = _
  rw [h,h]
  unfold fourier
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,character_add,Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro c _
  have eq := euler_sign g.angle (character c g.op.mask) (char_squares _ _)
  rw [Complex.ofReal_mul] at eq
  rw [← eq]
  ring

private theorem propagate {L : ℕ} [NeZero L] (gs : List (Gate L))
    (u : Word L → ℂ) (ψ : State L) (h : ∀ x, ψ x = fourier u x) (x : Word L) :
    circuit gs ψ x = fourier (fun c => u c * Complex.exp ((phase gs c : ℂ)*Complex.I)) x := by
  induction gs generalizing ψ u with
  | nil => simpa [phase,circuit] using h x
  | cons g gs ih =>
    change circuit gs (rotate g ψ) x = _
    rw [ih _ _ (rotated u ψ g h)]
    congr 1
    funext c
    simp only [phase,List.map_cons,List.sum_cons,Complex.ofReal_add,add_mul,Complex.exp_add,mul_assoc]

/-- Every gate in the native circuit is diagonal on a Walsh character.
This is the normalized amplitude for the physical X readout. -/
theorem circuit_amplitude {L : ℕ} [NeZero L] (gs : List (Gate L)) (x : Word L) :
    circuit gs (input L) x =
      (((Real.sqrt ((2:ℝ)^Fintype.card (Edge L) * (cycles L).card))⁻¹ : ℝ) : ℂ) *
      ∑ c ∈ cycles L, (character c x : ℂ)*Complex.exp ((phase gs c : ℂ)*Complex.I) := by
  classical
  let t : ℝ := (Real.sqrt ((2:ℝ)^Fintype.card (Edge L)))⁻¹
  let u := fun c : Word L => ((t * uniformAmp (cycles L) c : ℝ) : ℂ)
  have init (v : Word L) : input L v = fourier u v := by
    rw [← cycle_state_x_readout]
    unfold hadamard Fourier.transform fourier
    change ((t * ∑ c, uniformAmp (cycles L) c * character v c : ℝ) : ℂ) = _
    simp only [Finset.mul_sum,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [character_comm v c]
    dsimp [u]
    push_cast
    ring
  rw [propagate gs u _ init]
  unfold fourier
  rw [show (Real.sqrt ((2:ℝ)^Fintype.card (Edge L) * (cycles L).card))⁻¹ =
    t * (Real.sqrt ((cycles L).card:ℝ))⁻¹ by
      dsimp [t]; rw [Real.sqrt_mul (by positivity),mul_inv]]
  rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (cycles L))
    (f:=fun c => u c * Complex.exp ((phase gs c : ℂ)*Complex.I) * (character c x : ℂ)) ?_]
  · apply Finset.sum_congr rfl
    intro c hc
    simp [u,uniformAmp,hc]
    ring
  · intro c _ hc
    simp [u,uniformAmp,hc]

/-- Reindex the Fourier sum by a physical qubit relabelling and cancel the global phase.
Only equality of the characters and of the diagonal phase on cycle words is needed. -/
theorem law_of_phase {L : ℕ} [NeZero L]
    (e : (TEdge L → ZMod 2) ≃ Word L) (edges : Fintype.card (TEdge L) = Fintype.card (Edge L))
    (cycles_same : ∀ c, c ∈ cycleWords L ↔ e c ∈ cycles L)
    (chars : ∀ x c, character (e x) (e c) = chi (dot x c))
    (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ)
    (gs : List (Gate L)) (offset : ℝ)
    (ph : ∀ c, c ∈ cycleWords L → circuitPhase α θ c = offset + phase gs (e c))
    (x : TEdge L → ZMod 2) :
    coherentLaw α θ x = ‖circuit gs (input L) (e x)‖^2 := by
  classical
  have map_cycles : (cycleWords L).map e.toEmbedding = cycles L := by
    ext d
    rcases e.surjective d with ⟨c,rfl⟩
    simp [← cycles_same]
  have card : (cycleWords L).card = (cycles L).card := by rw [← map_cycles,Finset.card_map]
  let g := Complex.exp ((offset : ℂ)*Complex.I)
  have he : coherentAmp α θ x = circuit gs (input L) (e x) * g := by
    rw [circuit_amplitude, ← card, ← edges, ← map_cycles, Finset.sum_map, mul_assoc]
    unfold coherentAmp
    simp only [Complex.ofReal_inv]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c hc
    simp only [Equiv.toEmbedding_apply]
    rw [ph c hc,character_comm (e c) (e x),chars x c]
    dsimp [g]
    rw [Complex.ofReal_add,mul_add,Complex.exp_add]
    rw [mul_comm (↑(phase gs (e c)) : ℂ) Complex.I,mul_comm (offset : ℂ) Complex.I]
    ring
  unfold coherentLaw
  rw [he,Complex.normSq_eq_norm_sq,norm_mul]
  simp [g,Complex.norm_exp_ofReal_mul_I]

end
end HiddenCodeSampling.PhysicalBorn

end

section
-- PhysicalCompilation

namespace HiddenCodeSampling.PhysicalCompilation
open PeakedCircuits.Torus HiddenCodeSampling.NativeTorus
open scoped BigOperators
open Classical
noncomputable section

variable {L : ℕ} [NeZero L]

abbrev LocalSlots (L : ℕ) [NeZero L] := ↥(layout L)
abbrev NativeSlots (L : ℕ) := TEdge L ⊕ ↥(gatePairs L)

def pulledAlpha (α : TEdge L → ℝ) (e : Edge L) := α ((edgeEquiv L).symm e)

def pulledTheta (θ : Sym2 (TEdge L) → ℝ) : Fault L → ℝ
  | .singleZ _ => 0
  | .doubleZ a b => θ s((edgeEquiv L).symm a,(edgeEquiv L).symm b)

def slotMask : NativeSlots L → TEdge L → ZMod 2
  | .inl i => Pi.single i 1
  | .inr p => pairVec p.1

def slotAngle (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) : NativeSlots L → ℝ
  | .inl i => betaAngle α θ i
  | .inr p => gammaAngle θ p.val

def gates (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) : List (Gate L) :=
  (layout L).toList.map (fun g => ⟨g,compiledAngles (layout L).toList (pulledAlpha α) (pulledTheta θ) g⟩)

structure SlotCoordinates (E : LocalSlots L ≃ NativeSlots L) : Prop where
  singles : ∀ i, (E.symm (.inl i)).val = .singleZ (edgeEquiv L i)
  pairs : ∀ s : ↥(gatePairs L), ∃ a b, s.val = s(a,b) ∧
    (E.symm (.inr s)).val = .doubleZ (edgeEquiv L a) (edgeEquiv L b)

private def incident (e : Edge L) : Fault L → Prop
  | .singleZ _ => False
  | .doubleZ a b => e=a ∨ e=b

theorem attached_sum {E : LocalSlots L ≃ NativeSlots L} (coords : SlotCoordinates E)
    (θ : Sym2 (TEdge L) → ℝ) (e : TEdge L) :
    (∑ g ∈ attachedPairs (layout L).toList (edgeEquiv L e), pulledTheta θ g) =
      ∑ s ∈ (gatePairs L).filter (fun s => e ∈ s), θ s := by
  classical
  let row : Fault L → ℝ := fun g => if incident (edgeEquiv L e) g then pulledTheta θ g else 0
  have srow (i : TEdge L) : row (E.symm (.inl i)).val = 0 := by
    simp [row,coords.singles,incident]
  have prow (p : ↥(gatePairs L)) :
      row (E.symm (.inr p)).val = if e ∈ p.val then θ p.val else 0 := by
    obtain ⟨a,b,hp,hg⟩ := coords.pairs p
    simp [row,hg,hp,incident,pulledTheta,Sym2.mem_iff]
  unfold attachedPairs
  rw [Finset.toList_toFinset,Finset.sum_filter,Finset.sum_filter]
  change (∑ g ∈ layout L, row g) = _
  rw [← Finset.sum_attach (layout L) row]
  change (∑ g : LocalSlots L, row g.val) = _
  rw [← Equiv.sum_comp E.symm, Fintype.sum_sum_type]
  simp only [srow,prow,Finset.sum_const_zero,zero_add]
  exact Finset.sum_attach (gatePairs L) (fun s => if e ∈ s then θ s else 0)

theorem angle_eq {E : LocalSlots L ≃ NativeSlots L} (coords : SlotCoordinates E)
    (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) (g : LocalSlots L) :
    compiledAngles (layout L).toList (pulledAlpha α) (pulledTheta θ) g.val =
      slotAngle α θ (E g) := by
  obtain ⟨k,rfl⟩ := E.symm.surjective g
  rcases k with i | p
  · rw [coords.singles,E.apply_symm_apply]
    simp only [compiledAngles,pulledAlpha,Equiv.symm_apply_apply,slotAngle,betaAngle,attached_sum coords]
    ring
  · obtain ⟨a,b,hp,hg⟩ := coords.pairs p
    rw [hg,E.apply_symm_apply]
    simp [compiledAngles,pulledTheta,slotAngle,gammaAngle,hp]

private theorem mask_single (i : TEdge L) : wordEquiv L (Pi.single i 1) = single (edgeEquiv L i) := by
  funext e
  obtain ⟨j,rfl⟩ := (edgeEquiv L).surjective e
  by_cases h : j=i <;> simp [single,h,wordEquiv,Pi.single_apply,Ne.symm]

private theorem mask_pair (p : ↥(gatePairs L)) {a b : TEdge L} (hp : p.val=s(a,b)) :
    wordEquiv L (pairVec p.val) = (Fault.doubleZ (edgeEquiv L a) (edgeEquiv L b)).mask := by
  have ne : a ≠ b := by
    have H := (Finset.mem_filter.mp p.2).2.1
    rw [hp] at H
    simpa using H
  funext e
  obtain ⟨j,rfl⟩ := (edgeEquiv L).surjective e
  by_cases h : j=a <;> by_cases q : j=b <;>
    simp_all [wordEquiv,Fault.mask,PeakedCircuits.Decoding.addMask,single,pairVec,Sym2.mem_iff]

theorem mask_eq {E : LocalSlots L ≃ NativeSlots L} (coords : SlotCoordinates E) (g : LocalSlots L) :
    wordEquiv L (slotMask (E g)) = g.val.mask := by
  obtain ⟨k,rfl⟩ := E.symm.surjective g
  rcases k with i | p
  · rw [coords.singles,E.apply_symm_apply]
    exact mask_single i
  · obtain ⟨a,b,hp,hg⟩ := coords.pairs p
    rw [hg,E.apply_symm_apply]
    exact mask_pair p hp

theorem phase_sum {E : LocalSlots L ≃ NativeSlots L} (coords : SlotCoordinates E)
    (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) (v : TEdge L → ZMod 2) :
    circuitPhase α θ v = (∑ s ∈ gatePairs L, θ s/4) +
      ((gates α θ).map fun g => g.angle * character g.op.mask (wordEquiv L v)).sum := by
  classical
  let F : NativeSlots L → ℝ := fun k => slotAngle α θ k * chi (dot (slotMask k) v)
  have zero (i : TEdge L) : dot (Pi.single i 1) v = v i := by
    change Pi.single i 1 ⬝ᵥ v = _; rw [single_dotProduct,one_mul]
  have rhs : (∑ k : NativeSlots L, F k) =
      (∑ i, betaAngle α θ i * chi (v i)) + ∑ s ∈ gatePairs L, gammaAngle θ s * chi (dot (pairVec s) v) := by
    rw [Fintype.sum_sum_type]
    simp only [F,slotAngle,slotMask,zero]
    congr 1
    exact Finset.sum_attach (gatePairs L) (fun s => gammaAngle θ s * chi (dot (pairVec s) v))
  rw [PhysicalPhase.compile_phase,add_assoc,←rhs]
  congr 1
  rw [← Equiv.sum_comp E F]
  unfold gates
  simp only [List.map_map,Function.comp_apply,Finset.sum_map_toList]
  rw [← Finset.sum_attach (layout L) (fun g => compiledAngles (layout L).toList (pulledAlpha α) (pulledTheta θ) g * character g.mask (wordEquiv L v))]
  apply Finset.sum_congr rfl
  intro g _
  simp only [F,←char_dot,mask_eq coords,angle_eq coords]
theorem native_phase {E : LocalSlots L ≃ NativeSlots L} (coords : SlotCoordinates E)
    (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) (v : TEdge L → ZMod 2) :
    circuitPhase α θ v = (∑ s ∈ gatePairs L, θ s/4) +
      PhysicalBorn.phase (gates α θ) (wordEquiv L v) := by
  rw [phase_sum coords,PhysicalBorn.phase]
  simp_rw [character_comm (wordEquiv L v)]

theorem native_pauli {E : LocalSlots L ≃ NativeSlots L} (coords : SlotCoordinates E)
    (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) (z : TEdge L → ZMod 2) (hz : z ∈ cycleCode L) :
    pauliMean α θ z = pauliFactors (wordEquiv L z) (gates α θ) := by
  classical
  let F : NativeSlots L → ℝ := fun k =>
    if dot z (slotMask k) = 0 then 1 else Real.cos (2*slotAngle α θ k)
  have zero (i : TEdge L) : dot z (Pi.single i 1) = z i := by
    change z ⬝ᵥ Pi.single i 1 = _; rw [dotProduct_single,mul_one]
  have rhs : (∏ k : NativeSlots L, F k) =
      (∏ i, if z i=0 then 1 else Real.cos (2*betaAngle α θ i)) *
      ∏ s ∈ gatePairs L, if dot z (pairVec s)=0 then 1 else Real.cos (2*gammaAngle θ s) := by
    rw [Fintype.prod_sum_type]
    simp only [F,slotAngle,slotMask,zero]
    congr 1
    exact Finset.prod_attach (gatePairs L)
      (fun s => if dot z (pairVec s)=0 then 1 else Real.cos (2*gammaAngle θ s))
  rw [PhysicalPauli.product_mean α θ z hz,←rhs,←Equiv.prod_comp E F]
  unfold gates pauliFactors
  simp only [List.map_map,Function.comp_apply,Finset.prod_map_toList]
  rw [← Finset.prod_attach (layout L) (fun g => if character (wordEquiv L z) g.mask = 1 then 1
    else Real.cos (2*compiledAngles (layout L).toList (pulledAlpha α) (pulledTheta θ) g))]
  apply Finset.prod_congr rfl
  intro g _
  have ch (b : ZMod 2) : chi b = 1 ↔ b = 0 := by
    by_cases h : b = 0 <;> norm_num [chi,h]
  simp only [F,←mask_eq coords g,char_dot,ch,angle_eq coords]

theorem pulledTheta_mem {E : LocalSlots L ≃ NativeSlots L} (coords : SlotCoordinates E)
    {p q : Edge L} (h : Fault.doubleZ p q ∈ layout L) :
    s((edgeEquiv L).symm p,(edgeEquiv L).symm q) ∈ gatePairs L := by
  let g : LocalSlots L := ⟨_,h⟩
  have he : (E.symm (E g)).val = Fault.doubleZ p q := by simp [g]
  cases hk : E g with
  | inl i =>
    rw [hk,coords.singles] at he
    contradiction
  | inr s =>
    obtain ⟨a,b,hs,hh⟩ := coords.pairs s
    rw [hk,hh] at he
    cases he
    simpa [hs] using s.prop

theorem pulledAlpha_bound {α : TEdge L → ℝ} {M : ℝ} (h : ∀ i, |α i| ≤ M)
    (e : Edge L) : |pulledAlpha α e| ≤ M := h _

theorem pulledTheta_bound {E : LocalSlots L ≃ NativeSlots L} (coords : SlotCoordinates E)
    {θ : Sym2 (TEdge L) → ℝ} {P : ℝ → Prop} (ht : ∀ s ∈ gatePairs L, P (θ s))
    {p q : Edge L} (hg : Fault.doubleZ p q ∈ layout L) : P (pulledTheta θ (.doubleZ p q)) :=
  ht _ (pulledTheta_mem coords hg)

end
end HiddenCodeSampling.PhysicalCompilation

end

section
-- PhysicalBridge

namespace HiddenCodeSampling.PhysicalBridge
open PeakedCircuits.Torus HiddenCodeSampling.NativeTorus
noncomputable section

/-- After identifying the torus coordinates, the single remaining input
to the Born-law identity is compilation of the diagonal phase. -/
theorem pointwise {L : ℕ} [NeZero L] (hL : 3≤L) (α : TEdge L → ℝ)
    (θ : Sym2 (TEdge L) → ℝ) (α' : Edge L → ℝ) (θ' : Fault L → ℝ)
    (offset : ℝ)
    (compiled : ∀ c, circuitPhase α θ c = offset + PhysicalBorn.phase
      (nativeCircuit α' θ') (wordEquiv L c))
    (x : TEdge L → ZMod 2) :
    coherentLaw α θ x =
      ‖circuit (nativeCircuit α' θ') (input L) (wordEquiv L x)‖^2 :=
  PhysicalBorn.law_of_phase (wordEquiv L) (Fintype.card_congr (edgeEquiv L))
    (cycles_iff hL) char_dot α θ (nativeCircuit α' θ') offset (fun c _ => compiled c) x

end
end HiddenCodeSampling.PhysicalBridge

end

section
-- Entry_theorem_4_3

open HiddenCodeSampling HiddenCodeSampling.PhysicalCompilation HiddenCodeSampling.NativeTorus PeakedCircuits.Torus

theorem nativeCompleteMeanGap (W : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ L : ℕ, 3 ≤ L → ∀ (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ), AngleConditions ε α θ →
        ∀ z : TEdge L → ZMod 2, InSW W z → wt z < 2 * L ^ 2 →
          ε ^ 2 / 4 ≤ pauliMean α θ z - cohMean α θ z := by
  apply MeanGapTransfer.gap W
  intro L inst hL ε hp α θ h
  let coords : SlotCoordinates (layoutEquiv hL) := ⟨layoutEquiv_single hL,layoutEquiv_pair hL⟩
  refine ⟨pulledAlpha α,pulledTheta θ,pulledAlpha_bound h.2,?_,?_,?_⟩
  · intro p q hg
    exact pulledTheta_bound coords (P:=fun t => t ∈ Set.Icc ε (2*ε)) h.1 hg
  · exact PhysicalBridge.pointwise hL α θ _ _ _ (native_phase coords α θ)
  · intro z hz
    exact native_pauli coords α θ z (by simpa [cycleWords] using hz)

end

section
-- PhysicalGeometry

namespace HiddenCodeSampling.PhysicalGeometry
open scoped BigOperators
open Classical
noncomputable section

private def prev {L : ℕ} (a : Fin L) : Fin L := (finRotate L).symm a

private theorem next_eq {L : ℕ} (hL : 3 ≤ L) (a : Fin L) : succMod a = finRotate L a := by
  letI : NeZero L := ⟨by omega⟩
  rw [finRotate_apply]
  apply Fin.ext
  change (a.val+1)%L = (a.val + 1%L)%L
  rw [Nat.mod_eq_of_lt (by omega : 1<L)]

private theorem prev_next {L : ℕ} (hL : 3 ≤ L) (a : Fin L) : prev (succMod a) = a := by
  rw [prev,next_eq hL,Equiv.symm_apply_apply]

private theorem next_ne {L : ℕ} (hL : 3 ≤ L) (a : Fin L) : succMod a ≠ a := by
  intro eq
  have v := congrArg Fin.val eq
  change (a.val+1)%L = a.val at v
  by_cases h : a.val+1 < L
  · rw [Nat.mod_eq_of_lt h] at v; omega
  · rw [show a.val+1=L by omega, Nat.mod_self] at v; omega

private def faceEdges {L : ℕ} (f : TVertex L) : Finset (TEdge L) :=
  {(f.1,f.2,0), (f.1,succMod f.2,0), (f.1,f.2,1), (succMod f.1,f.2,1)}

private def starEdges {L : ℕ} (v : TVertex L) : Finset (TEdge L) :=
  {(v.1,v.2,0), (prev v.1,v.2,0), (v.1,v.2,1), (v.1,prev v.2,1)}

private theorem char_face {L : ℕ} (f : TVertex L) (e : TEdge L) :
    faceVec f e = if e ∈ faceEdges f then 1 else 0 := by
  classical
  simp [faceVec,faceEdges]

private theorem star_mem {L : ℕ} (hL : 3 ≤ L) {v : TVertex L} {e : TEdge L}
    (h : IsEndpoint v e) : e ∈ starEdges v := by
  rcases e with ⟨x,y,d⟩
  fin_cases d <;> rcases h with rfl | rfl <;>
    simp [starEdges, TEdge.src,TEdge.tgt,prev_next hL]

private theorem card_four {A : Type} [DecidableEq A] (a b c d : A) :
    ({a,b,c,d} : Finset A).card ≤ 4 := by
  have h1 := Finset.card_insert_le a ({b,c,d} : Finset A)
  have h2 := Finset.card_insert_le b ({c,d} : Finset A)
  have h3 := Finset.card_insert_le c ({d} : Finset A)
  simp only [Finset.card_singleton] at h3
  omega

theorem face_weight {L : ℕ} (hL : 3 ≤ L) (f : TVertex L) : wt (faceVec f) = 4 := by
  classical
  have mem : (Finset.univ.filter fun e => faceVec f e ≠ 0) = faceEdges f := by
    ext e; simp [char_face]
  unfold wt
  rw [mem]
  have x := next_ne hL f.1
  have y := next_ne hL f.2
  simp [faceEdges,x,y,Ne.symm x,Ne.symm y]

private theorem gate_cover {L : ℕ} (hL : 3 ≤ L) : gatePairs L ⊆
    (Finset.univ : Finset (TVertex L)).biUnion (fun v => (starEdges v).sym2 ∪ (faceEdges v).sym2) := by
  classical
  intro p hp
  have rule := (Finset.mem_filter.mp hp).2
  induction p using Sym2.inductionOn with
  | _ x y =>
    rcases rule.2 with ⟨v,hv⟩ | ⟨v,hv⟩
    · exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,Finset.mem_union_left _ <|
        Finset.mk_mem_sym2_iff.mpr ⟨star_mem hL (hv _ (Sym2.mem_mk_left _ _)),
          star_mem hL (hv _ (Sym2.mem_mk_right _ _))⟩⟩
    · have h (e) (he : e ∈ s(x,y)) : e ∈ faceEdges v := by
        have h1 := hv e he
        by_contra hn
        simp [char_face,hn] at h1
      exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,Finset.mem_union_right _ <|
        Finset.mk_mem_sym2_iff.mpr ⟨h _ (Sym2.mem_mk_left _ _),h _ (Sym2.mem_mk_right _ _)⟩⟩

theorem number_of_pairs {L : ℕ} (hL : 3 ≤ L) : (gatePairs L).card ≤ 20 * L^2 := by
  classical
  have bound (s : Finset (TEdge L)) (h : s.card ≤ 4) : s.sym2.card ≤ 10 := by
    rw [Finset.card_sym2]
    exact (Nat.choose_le_choose 2 (show s.card+1≤5 by omega)).trans (by decide)
  calc
    _ ≤ _ := Finset.card_le_card (gate_cover hL)
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _v : TVertex L, 20 := by
      apply Finset.sum_le_sum
      intro v _
      refine (Finset.card_union_le ..).trans ?_
      exact Nat.add_le_add (bound _ (card_four ..)) (bound _ (card_four ..))
    _ = _ := by simp [TVertex,Fintype.card_prod,pow_two]; omega


private theorem incidence_split {L : ℕ} (hL : 3 ≤ L) (v : TVertex L) (e : TEdge L) :
    incidence L v e = (if v = e.src then 1 else 0) + (if v = e.tgt then 1 else 0) := by
  classical
  have ne : e.src ≠ e.tgt := by
    intro h
    unfold TEdge.tgt at h
    split at h
    · exact next_ne hL e.1 (congrArg Prod.fst h).symm
    · exact next_ne hL e.2.1 (congrArg Prod.snd h).symm
  by_cases a : v = e.src <;> by_cases b : v = e.tgt <;> simp_all [incidence,IsEndpoint]

theorem face_cycle {L : ℕ} (hL : 3 ≤ L) (f : TVertex L) : faceVec f ∈ cycleCode L := by
  classical
  change (incidence L).mulVec (faceVec f) = 0
  funext v
  unfold Matrix.mulVec dotProduct
  simp only [char_face, mul_ite, mul_one, mul_zero,Pi.zero_apply]
  rw [←Finset.sum_filter]
  have filt : Finset.univ.filter (fun e => e ∈ faceEdges f) = faceEdges f := by ext; simp
  rw [filt]
  have x := next_ne hL f.1
  have y := next_ne hL f.2
  simp [faceEdges,Ne.symm x,Ne.symm y,incidence_split hL,TEdge.src,TEdge.tgt]
  ring_nf
  simp [show (2 : ZMod 2) = 0 by decide]
  all_goals by_cases a : v = (succMod f.1,f.2) <;> by_cases b : v = (f.1,succMod f.2) <;>
    simp [a,b,x,y,Ne.symm x,Ne.symm y,show (1 : ZMod 2) + 1 = 0 by decide]

theorem face_support {L : ℕ} (hL : 3 ≤ L) (e : TEdge L) :
    (Finset.univ.filter fun f => faceVec f e ≠ 0).card ≤ 3 := by
  classical
  let B : Finset (TVertex L) := {(e.1,e.2.1), (prev e.1,e.2.1), (e.1,prev e.2.1)}
  have sub : (Finset.univ.filter fun f => faceVec f e ≠ 0) ⊆ B := by
    intro f hf
    have hm : e ∈ faceEdges f := by
      by_contra h
      simpa [char_face,h] using (Finset.mem_filter.mp hf).2
    simp only [faceEdges,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp [B,prev_next hL]
  exact (Finset.card_le_card sub).trans Finset.card_le_three


/-- The negative sum of all face parities. -/
def faceScore {L : ℕ} (x : TEdge L → ZMod 2) : ℝ :=
  -∑ f : TVertex L, chi (dot (faceVec f) x)

theorem score_cut {L : ℕ} (hL : 3 ≤ L) (c x : TEdge L → ZMod 2) (hc : c ∈ cutSpace L) :
    faceScore (c+x) = faceScore x := by
  obtain ⟨a,ha⟩ := hc
  change (incidence L).transpose.mulVec a = c at ha
  unfold faceScore
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  have ker : (incidence L).mulVec (faceVec f) = 0 := face_cycle hL f
  change chi (faceVec f ⬝ᵥ (c+x)) = _
  rw [dotProduct_add, dotProduct_comm (faceVec f) c, ←ha,Matrix.mulVec_transpose,
    ←Matrix.dotProduct_mulVec,ker]
  simp [dot,dotProduct]

theorem score_single {L : ℕ} (hL : 3 ≤ L) (e : TEdge L) (x : TEdge L → ZMod 2) :
    |faceScore (Pi.single e 1+x) - faceScore x| ≤ 6 := by
  classical
  have row (f : TVertex L) :
      |chi (dot (faceVec f) (Pi.single e 1+x)) - chi (dot (faceVec f) x)| ≤
        if faceVec f e ≠ 0 then 2 else 0 := by
    change |chi (faceVec f ⬝ᵥ (Pi.single e 1+x)) - chi (faceVec f ⬝ᵥ x)| ≤ _
    rw [dotProduct_add,dotProduct_single,mul_one]
    by_cases h : faceVec f e = 0
    · simp [h]
    · simp only [h,ne_eq,not_false_eq_true,if_true]
      unfold chi
      split <;> split <;> norm_num
  have sumBound := Finset.sum_le_sum (s:=Finset.univ) (fun f _ => row f)
  have size := face_support hL e
  unfold faceScore
  rw [show ∀ a b : ℝ, -a - -b = -(a-b) by intros;ring, abs_neg,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans (sumBound.trans ?_)
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact_mod_cast (show (Finset.univ.filter fun f => faceVec f e ≠ 0).card * 2 ≤ 6 by omega)

theorem score_pair {L : ℕ} (hL : 3 ≤ L) (s : Sym2 (TEdge L)) (hs : s ∈ gatePairs L)
    (x : TEdge L → ZMod 2) : |faceScore (pairVec s+x) - faceScore x| ≤ 12 := by
  classical
  induction s using Sym2.inductionOn with
  | _ p q =>
    have ne : p ≠ q := by
      have hh := (Finset.mem_filter.mp hs).2.1
      simpa using hh
    have pair : pairVec s(p,q) = Pi.single p 1 + Pi.single q 1 := by
      funext i
      by_cases hp : i=p <;> by_cases hq : i=q <;> simp_all [pairVec,Sym2.mem_iff,Pi.single_apply]
    rw [pair,add_assoc]
    have H := abs_sub_le (faceScore (Pi.single p 1+(Pi.single q 1+x)))
      (faceScore (Pi.single q 1+x)) (faceScore x)
    exact H.trans (by linarith [score_single hL p (Pi.single q 1+x),score_single hL q x])

end
end HiddenCodeSampling.PhysicalGeometry

end

namespace HiddenCodeSampling.PhysicalProof
open scoped BigOperators
open PhysicalProposals PhysicalCoins PhysicalGeometry
open Classical
noncomputable section

private def schedule {L : ℕ} (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) :=
  (Finset.univ : Finset (TEdge L)).toList.map
    (fun p => (⟨Pi.single p 1,betaAngle α θ p⟩ : Coin (TEdge L → ZMod 2))) ++
  (gatePairs L).toList.map
    (fun s => (⟨pairVec s,gammaAngle θ s⟩ : Coin (TEdge L → ZMod 2)))

private theorem mean_raw {L : ℕ} (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ)
    (f : (TEdge L → ZMod 2) → ℝ) (inv : ∀ c ∈ cutSpace L, ∀ x, f (c+x) = f x) :
    (∑ x, pauliLaw α θ x * f x) = coinMean f (schedule α θ) 0 :=
  (remove_cut f inv α θ).trans (expectation_over_faults f α θ).symm

private theorem score_tail {L : ℕ} (hL : 3 ≤ L) (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ)
    (ε : ℝ) (pos : 0 < ε) (small : ε ≤ 1) :
    let m := ∑ x, pauliLaw α θ x * faceScore x
    (∑ x, pauliLaw α θ x * ind (m+(L:ℝ)^2*ε^2/8 ≤ faceScore x)) ≤
      Real.exp (-(1/4000000 * (2*(L:ℝ)^2)*ε^4)) := by
  classical
  let gs := schedule α θ
  let m := coinMean faceScore gs 0
  let u := (L:ℝ)^2*ε^2/8
  let t := ε^2/65536
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ts : t*12 ≤ 1 := by dsimp [t]; nlinarith [mul_self_le_mul_self pos.le small]
  have lip (g : Coin (TEdge L → ZMod 2)) (hg : g ∈ gs) (x : TEdge L → ZMod 2) :
      |faceScore (g.mask + x) - faceScore x| ≤ 12 := by
    rcases List.mem_append.mp hg with h | h
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
      exact (score_single hL p x).trans (by norm_num)
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
      exact score_pair hL s (Finset.mem_toList.mp hs) x
  have hlen : (gs.length:ℝ) ≤ 22*(L:ℝ)^2 := by
    have H := number_of_pairs hL
    dsimp [gs,schedule]; simp only [List.length_append,List.length_map,Finset.length_toList,
      Finset.card_univ,TEdge,Fintype.card_prod,Fintype.card_fin]
    exact_mod_cast (show L*(L*2) + (gatePairs L).card ≤ 22*L^2 by nlinarith)
  have ex (x : TEdge L → ZMod 2) :
      ind (m+u ≤ faceScore x) ≤ Real.exp (-(t*(m+u))) * Real.exp (t*faceScore x) := by
    rw [←Real.exp_add]
    by_cases h : m+u ≤ faceScore x
    · simp only [ind,h,if_true,Real.one_le_exp_iff]
      nlinarith [mul_nonneg ht (sub_nonneg.mpr h)]
    · simp [ind,h,(Real.exp_pos _).le]
  simp only [mean_raw α θ _ (fun c hc x => score_cut hL c x hc)]
  change (∑ x, pauliLaw α θ x * ind (m+u ≤ faceScore x)) ≤ _
  rw [mean_raw α θ (fun x => ind (m+u≤faceScore x)) (by intro c hc x; rw [score_cut hL c x hc])]
  calc
    _ ≤ _ := coinMean_mono ex gs 0
    _ = _ := coinMean_mul _ _ gs 0
    _ ≤ Real.exp (-(t*(m+u))) * Real.exp (t*m + gs.length*(t*12)^2) :=
      mul_le_mul_of_nonneg_left (coin_mgf _ _ t 12 ht (by norm_num) ts lip _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have H := mul_le_mul_of_nonneg_right hlen (sq_nonneg (t*12))
      dsimp [u,t] at *
      nlinarith only [H, mul_nonneg (sq_nonneg (L:ℝ)) (by positivity : 0 ≤ ε^4)]

private theorem face_expectation {L : ℕ} (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) :
    (∑ x, pauliLaw α θ x * faceScore x) = - ∑ f : TVertex L, pauliMean α θ (faceVec f) := by
  classical
  simp only [faceScore,mul_neg,Finset.sum_neg_distrib,Finset.mul_sum,pauliMean]
  rw [Finset.sum_comm]

private theorem proposal_witness {L W T : ℕ} (hL : 3 ≤ L) (hW : 4 ≤ W)
    (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) (ε τ : ℝ) (tol : τ ≤ ε^2/8)
    (gap : ∀ f : TVertex L, ε^2/4 ≤ pauliMean α θ (faceVec f) - cohMean α θ (faceVec f))
    (pool : Fin T → TEdge L → ZMod 2) (l : List (Fin T)) (hl : l ≠ [])
    (passed : MeanTestSW α θ W τ (l.map pool)) :
    ∃ j, (∑ x, pauliLaw α θ x * faceScore x) + (L:ℝ)^2 * ε^2/8 ≤ faceScore (pool j) := by
  classical
  let M := (l.length : ℝ)
  have pos : 0 < M := by dsimp [M]; exact_mod_cast List.length_pos_iff.mpr hl
  have single (f : TVertex L) :
      (∑ i : Fin l.length, chi (dot (faceVec f) (pool (l.get i)))) ≤
        M*(pauliMean α θ (faceVec f)-ε^2/8) := by
    have w := face_weight hL f
    have P := (abs_le.mp (passed _ ⟨face_cycle hL f,by omega,by omega⟩)).2
    have sum_id : listMean (l.map pool) (faceVec f) =
        (∑ i : Fin l.length, chi (dot (faceVec f) (pool (l.get i))))/M := by
      unfold listMean
      simp only [List.length_map,List.map_map]
      congr 1
      let g := fun j : Fin T => chi (dot (faceVec f) (pool j))
      change (l.map g).sum = _
      have H : l.map g = List.ofFn (fun i : Fin l.length => g (l.get i)) := by
        apply List.ext_getElem <;> simp
      rw [H,List.sum_ofFn]
    rw [sum_id] at P
    apply (div_le_iff₀' pos).mp
    linarith only [P,gap f,tol]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun f _ => single f)
  rw [Finset.sum_comm,←Finset.mul_sum, Finset.sum_sub_distrib] at total
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,TVertex,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul] at total
  by_contra! no
  have strict : (∑ i : Fin l.length, faceScore (pool (l.get i))) <
      ∑ _i : Fin l.length, ((∑ x, pauliLaw α θ x * faceScore x)+(L:ℝ)^2*ε^2/8) := by
    haveI : Nonempty (Fin l.length) := ⟨⟨0,List.length_pos_iff.mpr hl⟩⟩
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => no (l.get i))
  rw [face_expectation] at strict
  simp only [faceScore,Finset.sum_neg_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at strict
  change _ < M * _ at strict
  nlinarith only [strict,total]

end
end HiddenCodeSampling.PhysicalProof

open HiddenCodeSampling HiddenCodeSampling.PhysicalGeometry HiddenCodeSampling.PhysicalProof HiddenCodeSampling.PhysicalProposals

theorem solution :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ W : ℕ, 4 ≤ W → ∀ τ : ℝ, τ ≤ ε ^ 2 / 8 →
        ∀ L : ℕ, 3 ≤ L → ∀ (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ), AngleConditions ε α θ →
          ∀ T : ℕ,
            poolPassProb α θ W τ T ≤ (T : ℝ) * Real.exp (-(c * (2 * (L : ℝ) ^ 2) * ε ^ 4)) ∧
            ∀ p₀ : ℝ, 0 < p₀ → p₀ ≤ poolPassProb α θ W τ T →
              p₀ * Real.exp (c * (2 * (L : ℝ) ^ 2) * ε ^ 4) ≤ (T : ℝ) := by
  classical
  obtain ⟨e₀,he₀,hgap⟩ := nativeCompleteMeanGap 4
  refine ⟨min e₀ 1,lt_min he₀ (by norm_num),1/4000000,by norm_num,?_⟩
  intro ε he hsmall W hW τ hτ L hL α θ hθ T
  have E := le_min_iff.mp hsmall
  have gap (f : TVertex L) : ε^2/4 ≤ pauliMean α θ (faceVec f)-cohMean α θ (faceVec f) := by
    have wt := face_weight hL f
    apply hgap ε he E.1 L hL α θ hθ (faceVec f) ⟨face_cycle hL f,by omega,by omega⟩
    rw [wt]
    nlinarith
  let m := (∑ x, pauliLaw α θ x * faceScore x)
  let rare := fun x : TEdge L → ZMod 2 => m+(L:ℝ)^2*ε^2/8 ≤ faceScore x
  have W := pool_union_bound α θ W T τ rare (fun pool l ne P => proposal_witness hL hW α θ ε τ hτ gap pool l ne P)
  have tail := score_tail hL α θ ε he E.2
  have upper := W.trans (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg T))
  refine ⟨upper,?_⟩
  intro p hp hpass
  rw [Real.exp_neg,←div_eq_mul_inv] at upper
  exact (le_div_iff₀ (Real.exp_pos _)).mp (hpass.trans upper)
