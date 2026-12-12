-- Prove2me | solution 1 for HighOrderDD.eq_S46
-- status  : ACCEPTED   (prove)
-- author  : @M3
-- created : 2026-12-12T14:52:39.056388+00:00
-- url     : https://prove2.me/submissions/5457087f-cb2d-4580-a8ec-d60142d6050b

import Mathlib
import Definitions.hex_a3.hex_56.Def_HighOrderDD_Switching
import Definitions.hex_7d.hex_d2.Def_HighOrderDD_Filter
import Definitions.hex_41.hex_e4.Def_QThermalClassical_pauliOp
import Theorems.hex_12.hex_58.Thm_BorsukUlam_exists_eq_neg

section

namespace PauliBalance

-- Each variable is the integral of the same real function over one sector.
-- Conjugation by a Pauli preserves its own axis and flips the other two.
theorem cancel (i x y z : ℝ) (hx : x = i) (hy : y = i) (hz : z = i) :
    i + x - y - z = 0 ∧
    i - x + y - z = 0 ∧
    i - x - y + z = 0 := by
  -- Replace each sector integral by the common value.
  rw [hx, hy, hz]
  -- Split the three equations and simplify each polynomial.
  constructor
  · ring
  constructor <;> ring

-- For the constant function 1, four equal intervals each contribute 1/4.
example : (1/4 : ℝ) + 1/4 - 1/4 - 1/4 = 0 :=
  (cancel (1/4) (1/4) (1/4) (1/4) rfl rfl rfl).1

end PauliBalance
end

section

namespace PauliBalance
open scoped Matrix

-- Local model using the mission's index order I, X, Y, Z.
abbrev QubitOp := Matrix (Fin 2) (Fin 2) ℂ

def pauli : Fin 4 → QubitOp :=
  ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

-- a is the error axis and g is the control sector.
def sign (a g : Fin 4) : ℝ :=
  if a = 0 ∨ g = 0 ∨ a = g then 1 else -1

/-- Compute the actual matrix conjugation, including the identity error. -/
theorem conjugation (a g : Fin 4) :
    (pauli g)ᴴ * pauli a * pauli g = sign a g • pauli a := by
  fin_cases a <;> fin_cases g <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauli, sign, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

/-- Step 1 applied to the signs obtained from the matrices. -/
theorem weighted_sign (a : Fin 4) (ha : a ≠ 0)
    (w : Fin 4 → ℝ) (hw : ∀ g, w g = w 0) :
    ∑ g, w g * sign a g = 0 := by
  obtain ⟨hX, hY, hZ⟩ := cancel (w 0) (w 1) (w 2) (w 3) (hw 1) (hw 2) (hw 3)
  have expand (f : Fin 4 → ℝ) : ∑ g, f g = f 0 + f 1 + f 2 + f 3 := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    simp only [add_zero, ← add_assoc]
    rfl
  rw [expand]
  fin_cases a
  · exact (ha rfl).elim
  all_goals
    simp [sign, show (3 : Fin 4) ≠ 2 by decide, show (2 : Fin 4) ≠ 3 by decide]
    linarith

/-- Equal sector weights cancel each nonidentity Pauli as a matrix. -/
theorem weighted_conjugation (a : Fin 4) (ha : a ≠ 0)
    (w : Fin 4 → ℝ) (hw : ∀ g, w g = w 0) :
    ∑ g, w g • ((pauli g)ᴴ * pauli a * pauli g) = 0 := by
  simp_rw [conjugation, smul_smul]
  rw [← Finset.sum_smul, weighted_sign a ha w hw, zero_smul]

end PauliBalance
end

section

namespace PauliBalance
open MeasureTheory

-- A single schedule labels time by I, X, Y or Z. Only [0,1] enters the integrals.
abbrev Schedule := ℝ → Fin 4

noncomputable def sector (s : Schedule) (f : ℝ → ℝ) (g : Fin 4) : ℝ → ℝ :=
  {t | s t = g}.indicator f

def Balanced (s : Schedule) (f : ℝ → ℝ) : Prop :=
  ∀ g, (∫ t in (0 : ℝ)..1, sector s f g t) = ∫ t in (0 : ℝ)..1, sector s f 0 t

variable {s : Schedule} {f : ℝ → ℝ}

-- Pointwise, only the term indexed by s t survives.
theorem split_weight (s : Schedule) (a : Fin 4) (f : ℝ → ℝ) (t : ℝ) :
    sign a (s t) * f t = ∑ g, sector s f g t * sign a g := by
  rw [Finset.sum_eq_single (s t)]
  · simp [sector, mul_comm]
  · intro g _ h
    simp [sector, Ne.symm h]
  · simp

theorem sector_integrable (hs : Measurable s) (hf : Continuous f) (a g : Fin 4) :
    IntervalIntegrable (fun t => sector s f g t * sign a g) volume 0 1 := by
  apply IntervalIntegrable.mul_const
  exact intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
    (hf.intervalIntegrable 0 1)).indicator (hs (measurableSet_singleton g)))

/-- A balanced weight cancels on all three error axes. -/
theorem weighted_integral (hs : Measurable s) (hf : Continuous f)
    (hb : Balanced s f) (a : Fin 4) (ha : a ≠ 0) :
    (∫ t in (0 : ℝ)..1, sign a (s t) * f t) = 0 := by
  simp_rw [split_weight s a f]
  rw [intervalIntegral.integral_finsetSum
    (f := fun g t => sector s f g t * sign a g) (fun g _ => sector_integrable hs hf a g)]
  simp_rw [intervalIntegral.integral_mul_const]
  exact weighted_sign a ha (fun g => ∫ t in (0 : ℝ)..1, sector s f g t) hb

theorem complex_integrable (hs : Measurable s) (hf : Continuous f) (a : Fin 4) :
    IntervalIntegrable (fun t => ((sign a (s t) * f t : ℝ) : ℂ)) volume 0 1 := by
  have h := IntervalIntegrable.sum Finset.univ
    (f := fun g t => sector s f g t * sign a g) (fun g _ => sector_integrable hs hf a g)
  have hr : IntervalIntegrable (fun t => sign a (s t) * f t) volume 0 1 := by
    simp_rw [split_weight s a f]
    exact h
  exact intervalIntegrable_iff.mpr (intervalIntegrable_iff.mp hr).ofReal

/-- Combine the cosine and sine cancellations into one Fourier zero. -/
theorem fourier_zero (hs : Measurable s) (k : ℝ)
    (hc : Balanced s (fun t => Real.cos (k*t))) (hd : Balanced s (fun t => Real.sin (k*t)))
    (a : Fin 4) (ha : a ≠ 0) :
    (∫ t in (0 : ℝ)..1, (sign a (s t) : ℂ) * Complex.exp (↑(k*t) * Complex.I)) = 0 := by
  have cc : Continuous (fun t : ℝ => Real.cos (k*t)) := by fun_prop
  have cs : Continuous (fun t : ℝ => Real.sin (k*t)) := by fun_prop
  simp_rw [Complex.exp_ofReal_mul_I, mul_add, ← mul_assoc, ← Complex.ofReal_mul]
  rw [intervalIntegral.integral_add (complex_integrable hs cc a)
      ((complex_integrable hs cs a).mul_const Complex.I),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, weighted_integral hs cc hc a ha,
    weighted_integral hs cs hd a ha]
  simp

/-- One schedule balanced for all 2M+1 weights suffices for the DC and notch conditions.
The existence of a schedule with the prescribed cut bound is a separate problem. -/
theorem simultaneous_notches {M : ℕ} (T : ℝ) (ω : Fin M → ℝ)
    (hs : Measurable s) (h0 : Balanced s (fun _ => 1))
    (hc : ∀ r, Balanced s (fun t => Real.cos (ω r * T * t)))
    (hd : ∀ r, Balanced s (fun t => Real.sin (ω r * T * t))) :
    ∀ a : Fin 4, a ≠ 0 →
      (∫ t in (0 : ℝ)..1, sign a (s t)) = 0 ∧
      ∀ r : Fin M,
        (∫ t in (0 : ℝ)..1, sign a (s t) * Real.cos (ω r * T * t)) = 0 ∧
        (∫ t in (0 : ℝ)..1, sign a (s t) * Real.sin (ω r * T * t)) = 0 ∧
        (T : ℂ) * (∫ t in (0 : ℝ)..1, (sign a (s t) : ℂ) *
          Complex.exp (↑(ω r * T * t) * Complex.I)) = 0 := by
  intro a ha
  constructor
  · simpa using weighted_integral hs continuous_const h0 a ha
  intro r
  refine ⟨weighted_integral hs (by fun_prop) (hc r) a ha,
          weighted_integral hs (by fun_prop) (hd r) a ha, ?_⟩
  rw [fourier_zero hs (ω r * T) (hc r) (hd r) a ha, mul_zero]

noncomputable def amplitude (s : Schedule) (a : Fin 4) (ω T : ℝ) : ℂ :=
  (T : ℂ) * ∫ t in (0 : ℝ)..1, (sign a (s t) : ℂ) *
    Complex.exp (↑(ω * T * t) * Complex.I)

/-- A zero on the first axis forces the cross-filter to vanish for any second axis. -/
theorem filter_zero (hs : Measurable s) (ω T : ℝ)
    (hc : Balanced s (fun t => Real.cos (ω*T*t)))
    (hd : Balanced s (fun t => Real.sin (ω*T*t)))
    (a b : Fin 4) (ha : a ≠ 0) :
    amplitude s a ω T * star (amplitude s b ω T) = 0 := by
  unfold amplitude
  rw [fourier_zero hs (ω*T) hc hd a ha, mul_zero, zero_mul]

end PauliBalance
end

section
open MeasureTheory Polynomial Filter Topology
namespace Necklace
noncomputable section
variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin (n+1) → ℝ
-- Restricted to the unit sphere this is the usual Borsuk–Ulam conclusion.
def Antipodes (n : ℕ) : Prop :=
  ∀ F : Vec n → Fin n → ℝ, (∀ x ≠ 0, ContinuousAt F x) →
    ∃ x ≠ 0, F x = F (-x)

def pos (x : Vec n) := {t : ℝ | 0 < (ofFn _ x).eval t}
lemma meas (x : Vec n) : MeasurableSet (pos x) :=
  measurableSet_lt measurable_const (ofFn _ x).continuous.measurable

lemma roots_ae {x : Vec n} (hx : x ≠ 0) :
    ∀ᵐ t : ℝ ∂volume, (ofFn _ x).eval t ≠ 0 := by
  have hp : ofFn _ x ≠ 0 := fun h => hx (injective_ofFn _ (h.trans (map_zero _).symm))
  filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ∉ (ofFn _ x).roots.toFinset from
    ae_iff.mpr (by simp only [not_not]; exact (ofFn _ x).roots.toFinset.finite_toSet.measure_zero volume)]
    with t ht
  exact fun h => ht (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h))

abbrev μ := volume.restrict (Set.Ioc (0:ℝ) 1)

lemma cont {f : ℝ → ℝ} (hf : Integrable f μ) {x : Vec n} (hx : x ≠ 0) :
    ContinuousAt (fun y : Vec n => ∫ t, (pos y).indicator f t ∂μ) x := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
  · exact Eventually.of_forall fun y => (hf.indicator (meas y)).aestronglyMeasurable
  · exact Eventually.of_forall fun y => Eventually.of_forall fun t => by
      by_cases h : t ∈ pos y <;> simp [h]
  · exact hf.norm
  · filter_upwards [ae_restrict_of_ae (s := Set.Ioc (0:ℝ) 1) (roots_ae hx)] with t ht
    have hc : Continuous (fun y : Vec n => (ofFn _ y).eval t) := by
      simp only [ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial]
      fun_prop
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne ht with h|h
    · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with y hy
      simp [pos, not_lt.mpr h.le, not_lt.mpr (le_of_lt hy)]
    · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with y hy
      simp [pos, h, show 0 < (ofFn _ y).eval t from hy]

def Splits (f : Fin n → ℝ → ℝ) (A : Set ℝ) :=
  ∀ j, (∫ t, A.indicator (f j) t ∂μ) = ∫ t, Aᶜ.indicator (f j) t ∂μ

theorem bisect (bu : Antipodes n) (f : Fin n → ℝ → ℝ) (hf : ∀ j, Integrable (f j) μ) :
    ∃ x : Vec n, x ≠ 0 ∧ Splits f (pos x) := by
  obtain ⟨x,hx,h⟩ := bu (fun y j => ∫ t, (pos y).indicator (f j) t ∂μ)
    (fun _ he => continuousAt_pi.mpr fun j => cont (hf j) he)
  refine ⟨x,hx,fun j => (congrFun h j).trans (integral_congr_ae ?_)⟩
  filter_upwards [ae_restrict_of_ae (s := Set.Ioc (0:ℝ) 1) (roots_ae hx)] with t ht
  simp only [Set.indicator, pos, Set.mem_compl_iff, Set.mem_ofPred_eq, map_neg, eval_neg]
  split_ifs <;> first | rfl | exfalso; apply ht; linarith

def cuts (x : Vec n) := (ofFn _ x).roots.toFinset.filter (fun t => t ∈ Set.Ioo (0:ℝ) 1)
lemma count (x : Vec n) : (cuts x).card ≤ n := by
  exact (Finset.card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) x))))

def Stable (A : Set ℝ) (C : Finset ℝ) :=
  ∀ u v : ℝ, 0 < u → u ≤ v → v < 1 → (∀ t ∈ Set.Icc u v, t ∉ C) → (u ∈ A ↔ v ∈ A)

lemma stable {x : Vec n} (hx : x ≠ 0) : Stable (pos x) (cuts x) := by
  intro u v hu huv hv h
  have hp : ofFn _ x ≠ 0 := fun e => hx (injective_ofFn _ (e.trans (map_zero _).symm))
  have no : (0:ℝ) ∉ (fun t => (ofFn _ x).eval t) '' Set.Icc u v := by
    rintro ⟨t,ht,he⟩
    exact h t ht (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he),
      hu.trans_le ht.1, ht.2.trans_lt hv⟩)
  exact ⟨by intro a; by_contra b'; exact (no (intermediate_value_Icc' huv
    (ofFn _ x).continuous.continuousOn ⟨le_of_not_gt b', le_of_lt a⟩)),
    by intro b; by_contra a'; exact (no (intermediate_value_Icc huv
    (ofFn _ x).continuous.continuousOn ⟨le_of_not_gt a', le_of_lt b⟩))⟩
end
end Necklace
end

section
open MeasureTheory PauliBalance
namespace Necklace
noncomputable section
variable {n : ℕ}
def label (A B D : Set ℝ) : Schedule := by
  classical
  exact fun t => if t ∈ A then (if t ∈ B then 0 else 1) else (if t ∈ D then 2 else 3)

def Piecewise (s : Schedule) (C : Finset ℝ) :=
  ∀ u v : ℝ, 0 < u → u ≤ v → v < 1 → (∀ t ∈ Set.Icc u v, t ∉ C) → s u = s v

lemma halves {f : ℝ → ℝ} (hf : Integrable f μ) {B : Set ℝ} (hb : MeasurableSet B)
    (he : (∫ t, B.indicator f t ∂μ) = ∫ t, Bᶜ.indicator f t ∂μ) :
    (∫ t, f t ∂μ) = 2 * ∫ t, B.indicator f t ∂μ := by
  rw [two_mul]
  calc
    _ = (∫ t, B.indicator f t ∂μ) + ∫ t, Bᶜ.indicator f t ∂μ := by
      rw [← integral_add (hf.indicator hb) (hf.indicator hb.compl)]
      congr 1
      funext t
      by_cases ht : t ∈ B <;> simp [ht]
    _ = _ := by rw [he]

lemma balance {f : ℝ → ℝ} (hf : Integrable f μ) {A B D : Set ℝ}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hd : MeasurableSet D)
    (one : (∫ t, A.indicator f t ∂μ) = ∫ t, Aᶜ.indicator f t ∂μ)
    (two : (∫ t, B.indicator (A.indicator f) t ∂μ) = ∫ t, Bᶜ.indicator (A.indicator f) t ∂μ)
    (three : (∫ t, D.indicator (Aᶜ.indicator f) t ∂μ) = ∫ t, Dᶜ.indicator (Aᶜ.indicator f) t ∂μ) :
    Balanced (label A B D) f := by
  classical
  have h := halves (hf.indicator ha) hb two
  have k := halves (hf.indicator ha.compl) hd three
  have eqs : sector (label A B D) f =
      ![B.indicator (A.indicator f), Bᶜ.indicator (A.indicator f),
        D.indicator (Aᶜ.indicator f), Dᶜ.indicator (Aᶜ.indicator f)] := by
    funext g t
    fin_cases g <;> by_cases a : t ∈ A <;> by_cases b : t ∈ B <;>
      by_cases d : t ∈ D <;> simp [sector, label, Set.indicator, a,b,d]
  intro g
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one, eqs]
  fin_cases g
  · rfl
  · exact two.symm
  · exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (k.symm.trans (one.symm.trans h))
  · exact three.symm.trans (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (k.symm.trans (one.symm.trans h)))

/-- Three binary splits, with the latter two restricted to opposite halves. -/
theorem four (bu : Antipodes n) (f : Fin n → ℝ → ℝ) (hf : ∀ j, Integrable (f j) μ) :
    ∃ (C : Finset ℝ) (s : Schedule), C.card ≤ 3*n ∧ (↑C : Set ℝ) ⊆ Set.Ioo 0 1 ∧
      Measurable s ∧ Piecewise s C ∧ ∀ j, Balanced s (f j) := by
  classical
  obtain ⟨x,hx,h1⟩ := bisect bu f hf
  obtain ⟨y,hy,h2⟩ := bisect bu (fun j => (pos x).indicator (f j))
    (fun j => (hf j).indicator (meas x))
  obtain ⟨z,hz,h3⟩ := bisect bu (fun j => (pos x)ᶜ.indicator (f j))
    (fun j => (hf j).indicator (meas x).compl)
  refine ⟨cuts x ∪ cuts y ∪ cuts z, label (pos x) (pos y) (pos z), ?_, ?_, ?_, ?_,
    fun j => balance (hf j) (meas x) (meas y) (meas z) (h1 j) (h2 j) (h3 j)⟩
  · have a := Finset.card_union_le (cuts x) (cuts y)
    have b := Finset.card_union_le (cuts x ∪ cuts y) (cuts z)
    have := count x
    have := count y
    have := count z
    omega
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_union, cuts, Finset.mem_filter] at ht
    tauto
  · exact Measurable.ite (meas x) (Measurable.ite (meas y) measurable_const measurable_const)
      (Measurable.ite (meas z) measurable_const measurable_const)
  · intro u v hu huv hv h
    simp only [Finset.mem_union, not_or] at h
    have a := stable hx u v hu huv hv (fun t ht => (h t ht).1.1)
    have b := stable hy u v hu huv hv (fun t ht => (h t ht).1.2)
    have d := stable hz u v hu huv hv (fun t ht => (h t ht).2)
    simp only [label, a,b,d]

end
end Necklace
end

section
open Metric
namespace Necklace
noncomputable section

-- Standard Borsuk–Ulam in ambient coordinates, without choosing an extension off the sphere.
def SphereBU (n : ℕ) : Prop :=
  ∀ F : EuclideanSpace ℝ (Fin (n+1)) → Fin n → ℝ,
    ContinuousOn F (sphere 0 1) → ∃ x ∈ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1,
      F x = F (-x)

theorem fromSphere {n : ℕ} (h : SphereBU n) : Antipodes n := by
  intro F hc
  let v : EuclideanSpace ℝ (Fin (n+1)) → Vec n := fun x i => x i
  have hv : Continuous v := by unfold v; fun_prop
  have hn : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1, v x ≠ 0 := by
    intro x hx he
    have hz : x = 0 := by ext i; exact congrFun he i
    simp [hz] at hx
  obtain ⟨x,hx,e⟩ := h (F ∘ v) (fun x hx =>
    ((hc _ (hn x hx)).comp hv.continuousAt).continuousWithinAt)
  exact ⟨v x,hn x hx,e⟩

-- In dimension one, a parabolic arc suffices.
end
end Necklace
end

section

namespace Necklace

abbrev UnitSphere (d : ℕ) :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) (1 : ℝ))

/-- The input matches SphereOddDegree.borsuk_ulam in akopjan/HamSandwich. -/
def HamSandwichBU (n : ℕ) : Prop :=
  ∀ f : C(UnitSphere (n + 1), EuclideanSpace ℝ (Fin (n + 1))),
    ∃ x, f x = f (-x)

theorem sphere_of_ham {n : ℕ} (h : HamSandwichBU n) : SphereBU (n+1) := by
  intro F hF
  let f : C(UnitSphere (n+1), EuclideanSpace ℝ (Fin (n+1))) :=
    ⟨fun x => WithLp.toLp 2 (F x.val), by
      have hc : Continuous (fun x : UnitSphere (n+1) => F x.val) :=
        continuousOn_iff_continuous_domRestrict.mp hF
      exact (PiLp.continuous_toLp 2 _).comp hc⟩
  obtain ⟨x,e⟩ := h f
  exact ⟨x.val,x.property,congrArg (fun z => WithLp.ofLp z) e⟩

/-- Only the even index 2M of the upstream theorem is needed for M frequencies. -/
theorem cuts_input (M : ℕ) (h : HamSandwichBU (2*M)) : Antipodes (2*M+1) :=
  fromSphere (sphere_of_ham h)

end Necklace
end


open PauliBalance
namespace Necklace

/-- Four equal sectors for any positive finite number of integrable real weights.
The cuts are interior and the label is constant on every cut-free subinterval. -/
theorem verified_four (n : ℕ) (f : Fin (n+1) → ℝ → ℝ)
    (hf : ∀ j, MeasureTheory.Integrable (f j) μ) :
    ∃ (C : Finset ℝ) (s : Schedule), C.card ≤ 3*(n+1) ∧ (↑C : Set ℝ) ⊆ Set.Ioo 0 1 ∧
      Measurable s ∧ Piecewise s C ∧ ∀ j, Balanced s (f j) :=
  four (fromSphere (sphere_of_ham (n := n) (BorsukUlam.exists_eq_neg (n+1)))) f hf

end Necklace


open QThermalClassical
namespace HighOrderDD
open PauliBalance Necklace MeasureTheory

private theorem sector_sign (a g : Fin 4) :
    conjSign (pauli1 g) (pauli1 a) = sign a g := by
  have mat : (pauli1 g).conjTranspose * pauli1 a * pauli1 g = sign a g • pauli1 a := by
    fin_cases a <;> fin_cases g <;> ext i j <;> cases i <;> cases j <;>
      norm_num [pauli1, sign, Fin.ext_iff, QAlgorithms.pauliX, QAlgorithms.pauliY,
        QAlgorithms.pauliZ, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply,
        Matrix.diagonal_apply, Complex.I_mul_I]
  have nz : pauli1 a ≠ 0 := by
    intro h
    have u := congrArg (fun m : Matrix Bool Bool ℂ => m false false) h
    have v := congrArg (fun m : Matrix Bool Bool ℂ => m false true) h
    fin_cases a <;> norm_num [pauli1, Fin.ext_iff, QAlgorithms.pauliX,
      QAlgorithms.pauliY, QAlgorithms.pauliZ] at u <;> norm_num [pauli1, Fin.ext_iff, QAlgorithms.pauliX, QAlgorithms.pauliY] at v
  unfold conjSign
  simp only [mat]
  unfold sign
  split
  · simp
  · apply if_neg
    intro h
    have e : (-1 : ℝ) = 1 := smul_left_injective ℝ nz (h.trans (one_smul ℝ _).symm)
    norm_num at e

/-- Equal counts at ordered points imply the same set of preceding cuts. -/
private theorem same_segment {C : Finset ℝ} {s : Schedule} (hp : Piecewise s C)
    {u v : ℝ} (hu : 0 < u) (hv : v < 1) (h : u ≤ v) (huc : u ∉ C)
    (he : segIndex (C.orderEmbOfFin rfl) u = segIndex (C.orderEmbOfFin rfl) v) :
    s u = s v := by
  let τ : Fin C.card → ℝ := C.orderEmbOfFin rfl
  let A := fun x => Finset.univ.filter (fun i => τ i ≤ x)
  have sub : A u ⊆ A v := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hi).2 h⟩
  have eq : A u = A v := Finset.eq_of_subset_of_card_le sub
    (show (A v).card = (A u).card from congrArg Fin.val he.symm).le
  apply hp u v hu h hv
  intro x hx hxc
  obtain ⟨i, rfl⟩ : x ∈ Set.range τ := by
    rw [show Set.range τ = ↑C from C.range_orderEmbOfFin rfl]
    exact hxc
  have hi : i ∈ A v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩
  rw [← eq] at hi
  exact huc ((le_antisymm hx.1 (Finset.mem_filter.mp hi).2).symm ▸ hxc)

/-- Factor the schedule through the segment index off a finite null set. -/
private theorem label_segments {C : Finset ℝ} {s : Schedule} (hp : Piecewise s C) :
    ∃ lab : Fin (C.card + 1) → Fin 4, ∀ᵐ t : ℝ, t ∈ Set.uIoc (0 : ℝ) 1 →
      lab (segIndex (C.orderEmbOfFin rfl) t) = s t := by
  classical
  let idx := segIndex (C.orderEmbOfFin rfl)
  let P := fun k t => t ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∉ C ∧ idx t = k
  refine ⟨fun k => if h : ∃ t, P k t then s h.choose else 0, ?_⟩
  have good : ∀ᵐ t : ℝ, t ∉ insert (1 : ℝ) (C : Set ℝ) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using ((C.finite_toSet.insert 1).measure_zero volume)
  filter_upwards [good] with t ht h
  rw [Set.uIoc_of_le zero_le_one] at h
  simp only [Set.mem_insert_iff, not_or, Finset.mem_coe] at ht
  have lt := lt_of_le_of_ne h.2 ht.1
  have ex : ∃ u, P (idx t) u := ⟨t, ⟨h.1,lt⟩, ht.2, rfl⟩
  rw [dif_pos ex]
  obtain ⟨hu,huc,he⟩ := ex.choose_spec
  rcases le_total ex.choose t with l|l
  · exact same_segment hp hu.1 lt l huc he
  · exact (same_segment hp h.1 hu.2 l ht.2 he.symm).symm

end HighOrderDD
open HighOrderDD PauliBalance Necklace MeasureTheory
theorem solution (T : ℝ) (M : ℕ) (ω : Fin M → ℝ) :
    ∃ L : ℕ, L ≤ 3 * (2 * M + 1) ∧ ∃ τ : Fin L → ℝ, IsPulseTimes τ ∧
      ∃ lab : Fin (L + 1) → Fin 4,
        (∀ a : Fin 4, a ≠ 0 →
          ∫ t in (0 : ℝ)..1, switchingFn τ (fun ℓ => pauli1 (lab ℓ)) (pauli1 a) t = 0) ∧
        (∀ a : Fin 4, a ≠ 0 → ∀ r : Fin M,
          (∫ t in (0 : ℝ)..1,
              switchingFn τ (fun ℓ => pauli1 (lab ℓ)) (pauli1 a) t * Real.cos (ω r * T * t)) = 0 ∧
          (∫ t in (0 : ℝ)..1,
              switchingFn τ (fun ℓ => pauli1 (lab ℓ)) (pauli1 a) t * Real.sin (ω r * T * t)) = 0) ∧
        (∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → ∀ r : Fin M,
          controlAmp (switchingFn τ (fun ℓ => pauli1 (lab ℓ)) (pauli1 a)) (ω r) T = 0 ∧
          filterFn (switchingFn τ (fun ℓ => pauli1 (lab ℓ)) (pauli1 a))
            (switchingFn τ (fun ℓ => pauli1 (lab ℓ)) (pauli1 b)) (ω r) T = 0) := by
  rw [two_mul]
  let c := fun r t => Real.cos (ω r * T * t)
  let d := fun r t => Real.sin (ω r * T * t)
  let f : Fin (M+M+1) → ℝ → ℝ := Fin.cons (fun _ => 1) (Fin.append c d)
  have hf : ∀ j, Continuous (f j) := by
    intro j
    cases j using Fin.cases with
    | zero => simp [f]; exact continuous_const
    | succ j =>
      cases j using Fin.addCases with
      | left i => simp [f,c]; fun_prop
      | right i => simp only [f, Fin.cons_succ, Fin.append_right, d]; fun_prop
  obtain ⟨C,s,hC,hi,hs,hp,hb⟩ := verified_four (M+M) f
    (fun j => ((hf j).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
  have h0 : Balanced s (fun _ => 1) := by simpa [f] using hb 0
  have hc : ∀ i, Balanced s (c i) := fun i => by simpa [f] using hb (Fin.castAdd M i).succ
  have hd : ∀ i, Balanced s (d i) := fun i => by simpa only [f, Fin.cons_succ, Fin.append_right] using hb (Fin.natAdd M i).succ
  obtain ⟨lab,hl⟩ := label_segments hp
  let τ : Fin C.card → ℝ := C.orderEmbOfFin rfl
  refine ⟨C.card,hC,τ,⟨(C.orderEmbOfFin rfl).strictMono,
    fun i => hi (C.orderEmbOfFin_mem rfl i)⟩,lab,?_⟩
  let y := fun a => switchingFn τ (fun ℓ => pauli1 (lab ℓ)) (pauli1 a)
  have hy (a : Fin 4) : ∀ᵐ t : ℝ, t ∈ Set.uIoc (0 : ℝ) 1 → y a t = sign a (s t) := by
    filter_upwards [hl] with t ht h
    exact (sector_sign a (lab (segIndex τ t))).trans (congrArg (sign a) (ht h))
  have H := simultaneous_notches T ω hs h0 hc hd
  refine ⟨fun a ha => (intervalIntegral.integral_congr_ae (hy a)).trans (H a ha).1, ?_, ?_⟩
  · intro a ha r
    constructor
    · refine Eq.trans (intervalIntegral.integral_congr_ae ?_) ((H a ha).2 r).1
      filter_upwards [hy a] with t ht h
      exact congrArg (fun x => x * Real.cos (ω r * T * t)) (ht h)
    · refine Eq.trans (intervalIntegral.integral_congr_ae ?_) ((H a ha).2 r).2.1
      filter_upwards [hy a] with t ht h
      exact congrArg (fun x => x * Real.sin (ω r * T * t)) (ht h)
  · intro a b ha _ r
    have amp : controlAmp (y a) (ω r) T = 0 := by
      unfold controlAmp
      refine Eq.trans (congrArg ((T : ℂ) * ·) (intervalIntegral.integral_congr_ae ?_))
        ((H a ha).2 r).2.2
      filter_upwards [hy a] with t ht h
      rw [ht h, Complex.ofReal_mul, Complex.ofReal_mul]
      congr 2
      ring
    exact ⟨amp, (congrArg (· * (starRingEnd ℂ) (controlAmp (y b) (ω r) T)) amp).trans
      (zero_mul _)⟩
