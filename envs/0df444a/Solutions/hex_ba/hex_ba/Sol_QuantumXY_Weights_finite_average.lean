-- Prove2me | solution 1 for QuantumXY.Weights.finite_average
-- status  : ACCEPTED   (prove)
-- author  : @alingalatan
-- created : 2026-12-18T20:19:40.531943+00:00
-- url     : https://prove2.me/submissions/1721e858-906a-434b-ae67-f59340f857b0

import Definitions.hex_d7.hex_b1.Def_QuantumXYModel
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Theorems.hex_7f.hex_d4.Thm_QuantumXY_Refined_Cert_full_cover

/-! The finite sampling guarantee. Ported from Alin Galatan, Beyond 5/7 for the quantum XY Hamiltonian, v2. SPDX-License-Identifier: Apache-2.0 -/

section
-- QuantumXY.Vertex
/-! Shared scalar definitions: the Gaussian rounding constant, the vertex
residual and the local data of one endpoint of an edge. -/
noncomputable section
namespace QuantumXY

def α : ℝ := 9349 / 10000

def residual (y s b : ℝ) : ℝ := ((y-s)^2 + b - s^2)/(1+y)

/-- The last bound is the squared triangle inequality. The penultimate bound
uses the existence of exact optimal vectors, even when t is approximate. -/
structure EndPoint (y q t e : ℝ) : Prop where
  y0 : 0 ≤ y
  y1 : y ≤ 1
  q0 : 0 ≤ q
  e0 : 0 ≤ e
  e2 : e ≤ 2
  cap : q-y ≤ 1-q
  triangle : y^2+q^2-2*y*q*t ≤ (1-q+e)^2

end QuantumXY
end
end

section
-- QuantumXY.CertBase
/-! Common denominator and the degree-10 rational absolute-moment polynomial. -/
noncomputable section
namespace QuantumXY.Refined.Cert

/-- Expose the usual division notation when reasoning about the integer bounds. -/
theorem div_eq {x y : ℕ} : Nat.div x y = x / y := rfl

def val (n : ℕ) : ℝ := (n : ℝ) / U
lemma val_eq (n : ℕ) : val n = (n:ℝ)/1000000 := by norm_num [val, U]
lemma val_nonneg (n : ℕ) : 0 ≤ val n := by rw [val_eq]; positivity
@[simp] lemma val_zero : val 0 = 0 := by norm_num [val_eq]
@[simp] lemma val_one : val U = 1 := by norm_num [val_eq, U]
lemma val_mono {n m : ℕ} (h : n ≤ m) : val n ≤ val m := by
  rw [val_eq, val_eq]
  gcongr

def curve (t : ℝ) : ℝ :=
  6366197/10000000*(1+t^2/3+4*t^4/45+64*t^6/1575+256*t^8/11025+16384*t^10/1091475)

end QuantumXY.Refined.Cert
end
end

section
-- QuantumXY.Phase
/-! Gaussian phase rounding. The series identity is a hypothesis of this file;
`signed_phase` in `QuantumXY/Series.lean` proves it for the signed moment.
The supporting line below is proved directly from the first eight terms. -/
noncomputable section
namespace QuantumXY

def coeff : ℕ → ℝ
  | 0 => 1
  | k+1 => coeff k * (2*(k : ℝ)+1)^2 / (4*(k+1 : ℝ)*(k+2 : ℝ))

lemma coeff_pos (k : ℕ) : 0 < coeff k := by
  induction k with
  | zero => norm_num [coeff]
  | succ k ih => rw [coeff]; positivity

/-- The data needed from the normalized Gaussian phase identity, including endpoints. -/
structure Phase (F : ℝ → ℝ) : Prop where
  series : ∀ t : ℝ, -1 ≤ t → t ≤ 1 →
    HasSum (fun k : ℕ => Real.pi/4 * coeff k * t^(2*k+1)) (F t)
  one : F 1 = 1

def excess (F : ℝ → ℝ) (t : ℝ) : ℝ := 1 + F t - α*(1+t)

variable {F : ℝ → ℝ}

theorem negative_phase (hf : Phase F) {t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 0) : t ≤ F t := by
  have h := hf.series 1 (by norm_num) le_rfl
  simp only [one_pow, mul_one, hf.one] at h
  have h' := h.mul_right t
  rw [one_mul] at h'
  refine hasSum_le (fun k => ?_) h' (hf.series t ht (by linarith))
  have hc := coeff_pos k
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [pow_succ, pow_mul]
  have hs : t^2 ≤ 1 := by nlinarith
  simpa only [one_mul] using
    mul_le_mul_of_nonpos_right (pow_le_one₀ (sq_nonneg t) hs : (t^2)^k ≤ 1) ht'

/-- The tangent inequality for a monomial on the nonnegative half-line. -/
private lemma tangent_pow (n : ℕ) {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) :
    r^n * (((n : ℝ)+1)*x - n*r) ≤ x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 ≤ (x-r)*(x^(n+1)-r^(n+1)) := by
      rcases le_total r x with h | h
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hr h _))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (pow_le_pow_left₀ hx h _))
    push_cast
    rw [pow_succ x (n+1)]
    rw [pow_succ r n] at h ⊢
    linarith only [h, mul_le_mul_of_nonneg_left ih hr]

private def support (r t : ℝ) : ℝ :=
  1 - α*(1+t) + ∑ k ∈ Finset.range 8,
    31415926/40000000 * coeff k * (r^(2*k)*((2*(k : ℝ)+1)*t - 2*k*r))

private lemma support_le (hf : Phase F) {r t : ℝ} (hr : 0 ≤ r)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : support r t ≤ excess F t := by
  have h := hf.series t (by linarith) ht'
  unfold support excess
  rw [show 1 + F t - α*(1+t) = 1 - α*(1+t) + F t by ring]
  apply add_le_add_right
  have hp : (31415926 : ℝ)/40000000 ≤ Real.pi/4 := by linarith [Real.pi_gt_d20]
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (sum_le_hasSum _ ?_ h)
  · have hc := coeff_pos k
    have hm := tangent_pow (2*k) ht hr
    push_cast at hm
    exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 31415926/40000000*coeff k)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hc.le) (by positivity))
  · intro k _
    have hc := coeff_pos k
    positivity

set_option maxHeartbeats 1500000 in
/-- The single supporting line at 0.6171 suffices on [0,1]. -/
theorem excess_nonneg (hf : Phase F) {t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1) :
    0 ≤ excess F t := by
  rcases le_total t 0 with h | h
  · unfold excess α
    linarith [negative_phase hf ht h]
  refine le_trans ?_ (support_le hf (by norm_num : (0 : ℝ) ≤ 6171/10000) h ht')
  norm_num [support, α, Finset.sum_range_succ, coeff]
  linarith

end QuantumXY
end
end

section
-- QuantumXY.Graph
/-! A normalized undirected weighted graph as a reversible transition matrix.
Zero-weight edges are harmless. For a graph with positive degrees d i = ∑ j, w i j
take μ i = d i / T and q i j = w i j / d i, where T = ∑ i, d i is the sum of the
weights over ordered pairs (`Weights.normalize`). -/
noncomputable section
namespace QuantumXY

variable {V : Type*} [Fintype V]

def mean (p f : V → ℝ) : ℝ := ∑ i, p i * f i

lemma mean_add (p f g : V → ℝ) :
    mean p (fun i => f i + g i) = mean p f + mean p g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

lemma mean_sub (p f g : V → ℝ) :
    mean p (fun i => f i - g i) = mean p f - mean p g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

lemma mean_mul (p f : V → ℝ) (a : ℝ) :
    mean p (fun i => a * f i) = a * mean p f := by
  simp only [mean, Finset.mul_sum, mul_left_comm a]

lemma mean_const {p : V → ℝ} (hp : ∑ i, p i = 1) (a : ℝ) :
    mean p (fun _ => a) = a := by
  simp only [mean, ← Finset.sum_mul, hp, one_mul]

lemma mean_mono {p f g : V → ℝ} (hp : ∀ i, 0 ≤ p i) (h : ∀ i, f i ≤ g i) :
    mean p f ≤ mean p g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)

structure Graph (V : Type*) [Fintype V] where
  μ : V → ℝ
  q : V → V → ℝ
  μ0 : ∀ i, 0 ≤ μ i
  q0 : ∀ i j, 0 ≤ q i j
  total : ∑ i, μ i = 1
  row : ∀ i, ∑ j, q i j = 1
  balance : ∀ i j, μ i * q i j = μ j * q j i

namespace Graph

variable (G : Graph V)

/-- Average over oriented edges, each counted with half the undirected weight. -/
def arc (f : V → V → ℝ) : ℝ := mean G.μ fun i => mean (G.q i) (f i)

lemma swap (f : V → V → ℝ) : G.arc (fun i j => f j i) = G.arc f := by
  unfold arc mean
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by rw [G.balance j i]

lemma left (f : V → ℝ) : G.arc (fun i _ => f i) = mean G.μ f := by
  unfold arc
  simp only [mean_const (G.row _)]

lemma right (f : V → ℝ) : G.arc (fun _ j => f j) = mean G.μ f :=
  (G.swap (fun i _ => f i)).trans (G.left f)

lemma arc_const (a : ℝ) : G.arc (fun _ _ => a) = a :=
  (G.left (fun _ => a)).trans (mean_const G.total a)

lemma arc_add (f g : V → V → ℝ) :
    G.arc (fun i j => f i j + g i j) = G.arc f + G.arc g := by
  simp only [arc, mean_add]

lemma arc_sub (f g : V → V → ℝ) :
    G.arc (fun i j => f i j - g i j) = G.arc f - G.arc g := by
  simp only [arc, mean_sub]

lemma arc_mul (f : V → V → ℝ) (a : ℝ) :
    G.arc (fun i j => a * f i j) = a * G.arc f := by
  simp only [arc, mean_mul]

lemma arc_mono {f g : V → V → ℝ} (h : ∀ i j, f i j ≤ g i j) : G.arc f ≤ G.arc g :=
  mean_mono G.μ0 fun i => mean_mono (G.q0 i) (h i)

/-- Cauchy–Schwarz for the vertex distribution, by nonnegativity of variance. -/
lemma square_mean (f : V → ℝ) : (mean G.μ f)^2 ≤ mean G.μ (fun i => (f i)^2) := by
  have h := mean_mono G.μ0 (f := fun i => (2 * mean G.μ f) * f i)
    (g := fun i => (f i)^2 + (mean G.μ f)^2)
    (fun i => by nlinarith [sq_nonneg (f i - mean G.μ f)])
  rw [mean_mul, mean_add, mean_const G.total] at h
  linarith

end Graph
end QuantumXY
end
end

section
-- QuantumXY.Dual
/-! The dual quadratic form and its residual estimate (3), directly for vector
inputs. The proof tests positivity on f minus the scaled residual. -/
noncomputable section
namespace QuantumXY
variable {V H : Type*} [Fintype V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def corr (f : V → H) (i j : V) : ℝ := -inner ℝ (f i) (f j)

omit [Fintype V] in
lemma corr_bounds {f : V → H} (hf : ∀ i, ‖f i‖ = 1) (i j : V) :
    -1 ≤ corr f i j ∧ corr f i j ≤ 1 := by
  have h := abs_real_inner_le_norm (f i) (f j)
  rw [hf, hf, one_mul, abs_le] at h
  unfold corr
  constructor <;> linarith

namespace Graph
variable (G : Graph V)

def nbr (f : V → H) (i : V) : H := ∑ j, G.q i j • f j
def action (y : V → ℝ) (f : V → H) (i : V) : H := y i • f i + G.nbr f i
def err (y : V → ℝ) (f : V → H) (i : V) : ℝ := ‖G.action y f i‖
def form (y : V → ℝ) (f g : V → H) : ℝ :=
  mean G.μ fun i => inner ℝ (f i) (G.action y g i)

lemma form_expand (y : V → ℝ) (f g : V → H) :
    G.form y f g = mean G.μ (fun i => y i * inner ℝ (f i) (g i)) +
      G.arc (fun i j => inner ℝ (f i) (g j)) := by
  simp only [form, action, inner_add_right, real_inner_smul_right, mean_add, arc]
  simp only [nbr, inner_sum, real_inner_smul_right, mean]

lemma form_symm (y : V → ℝ) (f g : V → H) : G.form y f g = G.form y g f := by
  rw [form_expand, form_expand, ← G.swap (fun i j => inner ℝ (g i) (f j))]
  simp only [real_inner_comm (g _) (f _)]

lemma form_sub (y : V → ℝ) (f g h : V → H) :
    G.form y f (g-h) = G.form y f g - G.form y f h := by
  have hs : ∀ i, G.action y (g-h) i = G.action y g i - G.action y h i := by
    intro i
    simp only [action, Pi.sub_apply, nbr, smul_sub, Finset.sum_sub_distrib, sub_add_sub_comm]
  simp only [form, hs, inner_sub_right, mean_sub]

lemma form_upper (y : V → ℝ) (f : V → H) :
    G.form y f f ≤ mean G.μ (fun i => (1+y i)*‖f i‖^2) := by
  have h := G.arc_mono (f := fun i j => 2 * inner ℝ (f i) (f j))
    (g := fun i j => ‖f i‖^2 + ‖f j‖^2) (fun i j => by
      have hh := sq_nonneg ‖f i - f j‖
      rw [norm_sub_sq_real] at hh
      linarith)
  rw [arc_mul, arc_add, left, right] at h
  rw [form_expand]
  simp only [real_inner_self_eq_norm_sq, add_mul, one_mul, mean_add]
  linarith

lemma form_unit {f : V → H} (y : V → ℝ) (hf : ∀ i, ‖f i‖ = 1) :
    G.form y f f = mean G.μ y - G.arc (corr f) := by
  rw [form_expand]
  simp only [real_inner_self_eq_norm_sq, hf, one_pow, mul_one, arc, corr, mean,
    mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]

/-- Schur estimate for the weighted SDP dual. -/
theorem schur {y : V → ℝ} (hy : ∀ i, 0 ≤ y i)
    (psd : ∀ f : V → H, 0 ≤ G.form y f f) (f : V → H) :
    mean G.μ (fun i => (G.err y f i)^2 / (1+y i)) ≤ G.form y f f := by
  let h := fun i => (1+y i)⁻¹ • G.action y f i
  have id₁ : ∀ i, inner ℝ (h i) (G.action y f i) = (G.err y f i)^2 / (1+y i) := by
    intro i
    simp only [h, real_inner_smul_left, real_inner_self_eq_norm_sq, err]
    ring
  have id₂ : ∀ i, (1+y i)*‖h i‖^2 = (G.err y f i)^2 / (1+y i) := by
    intro i
    have hp : 0 < 1+y i := by linarith [hy i]
    simp only [h, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), err]
    field_simp
  have hp := psd (f-h)
  rw [form_sub, G.form_symm y (f-h) f, form_sub,
    G.form_symm y (f-h) h, form_sub, G.form_symm y f h] at hp
  have he : G.form y h f = mean G.μ (fun i => (G.err y f i)^2 / (1+y i)) := by
    simp only [form, id₁]
  have hb := G.form_upper y h
  simp only [id₂] at hb
  linarith only [hp, hb, he]

def localX (g : V → H) (i : V) : ℝ := mean (G.q i) (corr g i)
def localB (g : V → H) (i : V) : ℝ := ‖G.nbr g i‖^2

lemma inner_nbr (g : V → H) (i : V) :
    inner ℝ (g i) (G.nbr g i) = -G.localX g i := by
  simp only [localX, corr, mean, nbr, inner_sum, real_inner_smul_right, mul_neg,
    Finset.sum_neg_distrib, neg_neg]

/-- Inequality (3), including the exact loss of the quantum Gram vectors. -/
theorem trace_bound {y : V → ℝ} (hy : ∀ i, 0 ≤ y i)
    (psd : ∀ f : V → H, 0 ≤ G.form y f f) {g : V → H} (hg : ∀ i, ‖g i‖ = 1) :
    mean G.μ (fun i => residual (y i) (G.localX g i) (G.localB g i)) ≤
      mean G.μ y - G.arc (corr g) := by
  have h := G.schur hy psd g
  rw [form_unit G y hg] at h
  have he : ∀ i, residual (y i) (G.localX g i) (G.localB g i) =
      (G.err y g i)^2 / (1+y i) := by
    intro i
    unfold residual err action localB
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hy i), hg,
      real_inner_smul_left, inner_nbr]
    ring
  simp only [he]
  exact h

end Graph
end QuantumXY
end
end

section
-- QuantumXY.SDP
/-! From the dual certificate to the geometric constraints and a bound on
the mean error of any nearly optimal solution. -/
noncomputable section
namespace QuantumXY.Graph
variable {V H : Type*} [Fintype V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {G : Graph V} {y : V → ℝ}

/-- Standard SDP inputs. The minor is listed explicitly to separate the two
uses of dual positivity. The exact solution w is used only in the analysis. -/
structure Dual (G : Graph V) (y : V → ℝ) (w : V → H) : Prop where
  nonneg : ∀ i, 0 ≤ y i
  psd : ∀ f : V → H, 0 ≤ G.form y f f
  minor : ∀ i j, G.q i j * G.q j i ≤ y i * y j
  unit : ∀ i, ‖w i‖ = 1
  optimal : ∀ i, G.action y w i = 0

lemma nbr_le (G : Graph V) {v : V → H} (hv : ∀ i, ‖v i‖ = 1) (i : V) :
    ‖G.nbr v i‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (G.q0 i _), G.row, le_refl]

lemma omit_one (G : Graph V) {v : V → H} (hv : ∀ i, ‖v i‖ = 1) (i j : V) :
    ‖G.nbr v i - G.q i j • v j‖ ≤ 1-G.q i j := by
  classical
  have hm := Finset.mem_univ j
  unfold nbr
  rw [← Finset.sum_erase_add _ (fun k => G.q i k • v k) hm, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (G.q0 i _)]
  have he := Finset.sum_erase_add _ (G.q i) hm
  rw [G.row] at he
  linarith

lemma pair_norm (G : Graph V) {v : V → H} (hv : ∀ i, ‖v i‖ = 1) (y : V → ℝ) (i j : V) :
    ‖y i • v i + G.q i j • v j‖ ≤ 1-G.q i j + G.err y v i := by
  have h := norm_sub_le (G.action y v i) (G.nbr v i - G.q i j • v j)
  rw [show G.action y v i - (G.nbr v i - G.q i j • v j) =
    y i • v i + G.q i j • v j by unfold action; abel] at h
  unfold err
  linarith [G.omit_one hv i j]

variable {w v : V → H}

lemma Dual.upper (D : G.Dual y w) (i : V) : y i ≤ 1 := by
  have h := D.optimal i
  unfold action at h
  have hn := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (D.nonneg i), D.unit, mul_one] at hn
  exact hn.le.trans (G.nbr_le D.unit i)

lemma Dual.cap (D : G.Dual y w) (i j : V) : G.q i j-y i ≤ 1-G.q i j := by
  have h := G.pair_norm D.unit y i j
  rw [err, D.optimal, norm_zero, add_zero, add_comm] at h
  have hh := norm_sub_norm_le (G.q i j • w j) (-(y i • w i))
  rw [sub_neg_eq_add, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (G.q0 i j), abs_of_nonneg (D.nonneg i), D.unit, D.unit, mul_one, mul_one] at hh
  exact hh.trans h

theorem Dual.endpoint (D : G.Dual y w) (hv : ∀ i, ‖v i‖ = 1) (i j : V) :
    EndPoint (y i) (G.q i j) (corr v i j) (G.err y v i) := by
  have hi := D.nonneg i
  have hq := G.q0 i j
  refine ⟨hi, D.upper i, hq, norm_nonneg _, ?_, D.cap i j, ?_⟩
  · have h := norm_add_le (y i • v i) (G.nbr v i)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hi, hv, mul_one] at h
    unfold err action
    linarith [G.nbr_le hv i, D.upper i]
  · have h := G.pair_norm hv y i j
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hi, abs_of_nonneg hq, hv, hv, real_inner_smul_left, real_inner_smul_right] at hh
    unfold corr
    linarith only [hh]

theorem Dual.value (D : G.Dual y w) : G.arc (corr w) = mean G.μ y := by
  have h := G.form_unit y D.unit
  simp only [form, D.optimal, inner_zero_right, mean_const G.total] at h
  linarith

theorem Dual.stability (D : G.Dual y w) (hv : ∀ i, ‖v i‖ = 1) {ε : ℝ}
    (hgap : mean G.μ y - G.arc (corr v) ≤ ε) :
    mean G.μ (G.err y v) ≤ Real.sqrt (2*ε) := by
  have ht := G.schur D.nonneg D.psd v
  rw [form_unit G y hv] at ht
  have hh : mean G.μ (fun i => (G.err y v i)^2) ≤
      mean G.μ (fun i => 2 * ((G.err y v i)^2 / (1+y i))) := by
    refine mean_mono G.μ0 (fun i => ?_)
    have hp : 0 < 1+y i := by linarith [D.nonneg i]
    rw [← mul_div_assoc, le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left (show 1+y i ≤ 2 by linarith [D.upper i])
      (sq_nonneg _)).trans_eq (mul_comm _ _)
  rw [mean_mul] at hh
  have hs : (mean G.μ (G.err y v))^2 ≤ 2*ε := by
    linarith only [G.square_mean (G.err y v), hh, ht, hgap]
  exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hs)

end QuantumXY.Graph
end
end

section
-- QuantumXY.Budgets
/-! The spin and spectral inputs of the comparison and the singlet matching bound.
All quantities have been divided by the total edge weight. -/
noncomputable section
namespace QuantumXY.Graph
variable {V H : Type*} [Fintype V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def localT (G : Graph V) (z : V → V → ℝ) (i : V) : ℝ :=
  mean (G.q i) fun j => G.q i j * z i j

def energy (G : Graph V) (g : V → H) : ℝ := 1 + 2 * G.arc (corr g)

/-- Quantum input to the rounding theorem. Use a Gram realization g of the
averaged XX and YY correlations, z = -⟨ZZ⟩ and m = matching weight / total weight.
The spectral bound is required on every undirected edge subset. -/
structure Spin (G : Graph V) (g : V → H) (z : V → V → ℝ) (m : ℝ) : Prop where
  unit : ∀ i, ‖g i‖ = 1
  symm : ∀ i j, z i j = z j i
  upper : ∀ i j, z i j ≤ 1
  bell : ∀ i j, 2*corr g i j ≤ 1+z i j
  variance : ∀ i, (-2*G.localX g i)^2 ≤ 2*G.localB g i + 2*G.localT z i
  spectral : ∀ keep : V → V → ℝ, (∀ i j, keep i j = keep j i) →
    (∀ i j, keep i j = 0 ∨ keep i j = 1) →
    G.arc (fun i j => keep i j * (2*corr g i j + z i j - 1)) ≤ 2*m

variable {G : Graph V} {g v w : V → H} {z : V → V → ℝ} {m : ℝ} {y : V → ℝ}

/-- Full-modulus singlet matching bound, retaining -z on negative-z edges. -/
theorem Spin.matching_abs (S : G.Spin g z m) :
    2*G.arc (corr g) + G.arc (fun i j => |z i j|) ≤ 1+2*m := by
  let keep := fun i j => if 0 < 2*corr g i j + z i j - 1 then (1 : ℝ) else 0
  have h := S.spectral keep (by
    intro i j
    unfold keep corr
    rw [real_inner_comm (g j) (g i), S.symm i j]) (by
    intro i j
    unfold keep
    split <;> simp)
  have he := G.arc_mono (f := fun i j => 2*corr g i j + |z i j|)
    (g := fun i j => 1 + keep i j*(2*corr g i j + z i j - 1)) (by
      intro i j
      unfold keep
      have hb := S.bell i j
      rcases le_total 0 (z i j) with hz | hz
      · rw [abs_of_nonneg hz]
        split <;> linarith
      · rw [abs_of_nonpos hz]
        split <;> linarith)
  rw [arc_add, arc_mul, arc_add, arc_const] at he
  linarith only [h, he]

lemma row_le (G : Graph V) (y : V → ℝ) (hv : ∀ i, ‖v i‖ = 1) (i : V) :
    G.localX v i ≤ y i + G.err y v i := by
  have hh := abs_real_inner_le_norm (v i) (G.action y v i)
  rw [hv, one_mul, abs_le] at hh
  have h := hh.1
  unfold action at h
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, inner_nbr] at h
  unfold err action
  linarith

end QuantumXY.Graph
end
end

section
-- QuantumXY.Pauli
/-! Local Pauli algebra on the underlying real inner product space.
J = XY represents iZ, so that -⟪Jᵢψ,Jⱼψ⟫ is the negative ZZ correlation.
Only the real part of a complex inner product enters any energy. -/
noncomputable section
namespace QuantumXY

structure Pauli (V H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  X : V → H →ₗ[ℝ] H
  Y : V → H →ₗ[ℝ] H
  adjX : ∀ i a b, inner ℝ (X i a) b = inner ℝ a (X i b)
  adjY : ∀ i a b, inner ℝ (Y i a) b = inner ℝ a (Y i b)
  sqX : ∀ i a, X i (X i a) = a
  sqY : ∀ i a, Y i (Y i a) = a
  anti : ∀ i a, Y i (X i a) = -X i (Y i a)
  xx : ∀ {i j}, i ≠ j → ∀ a, X i (X j a) = X j (X i a)
  yy : ∀ {i j}, i ≠ j → ∀ a, Y i (Y j a) = Y j (Y i a)
  xy : ∀ {i j}, i ≠ j → ∀ a, X i (Y j a) = Y j (X i a)

namespace Pauli
variable {V H R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup R] [InnerProductSpace ℝ R] (P : Pauli V H)

def J (i : V) (a : H) := P.X i (P.Y i a)
def z (ψ : H) (i j : V) : ℝ := -inner ℝ (P.J i ψ) (P.J j ψ)
def pair (ψ : H) (i j : V) : H := P.X i (P.X j ψ) + P.Y i (P.Y j ψ)

/-- A real Gram realization of the two spin components. -/
def Gram (ψ : H) (g : V → R) : Prop :=
  ∀ i j, 2 * inner ℝ (g i) (g j) =
    inner ℝ (P.X i ψ) (P.X j ψ) + inner ℝ (P.Y i ψ) (P.Y j ψ)

lemma isoX (i : V) (a b : H) : inner ℝ (P.X i a) (P.X i b) = inner ℝ a b := by
  rw [P.adjX, P.sqX]

lemma isoY (i : V) (a b : H) : inner ℝ (P.Y i a) (P.Y i b) = inner ℝ a b := by
  rw [P.adjY, P.sqY]

lemma isoJ (i : V) (a b : H) : inner ℝ (P.J i a) (P.J i b) = inner ℝ a b := by
  rw [J, J, P.isoX, P.isoY]

lemma normJ (i : V) (a : H) : ‖P.J i a‖ = ‖a‖ := by
  have h := P.isoJ i a a
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (P.J i a), norm_nonneg a]

lemma skew (i : V) (a b : H) : inner ℝ a (P.J i b) = -inner ℝ (P.J i a) b := by
  unfold J
  rw [← P.adjX i a, ← P.adjY, P.anti, inner_neg_left]

variable {i j k : V} {ψ : H} {g : V → R}

lemma gram_unit (hψ : ‖ψ‖ = 1) (hg : P.Gram ψ g) (i : V) : ‖g i‖ = 1 := by
  have h := hg i i
  rw [P.isoX, P.isoY, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hψ] at h
  nlinarith [norm_nonneg (g i)]

lemma expectation (hg : P.Gram ψ g) (i j : V) :
    inner ℝ ψ (P.pair ψ i j) = -2*corr g i j := by
  unfold pair corr
  rw [inner_add_right, ← P.adjX, ← P.adjY, ← hg i j]
  ring

lemma cross (ψ : H) (hij : i ≠ j) (k : V) :
    inner ℝ (P.X i (P.X j ψ)) (P.Y i (P.Y k ψ)) =
      -inner ℝ (P.J i ψ) (P.X j (P.Y k ψ)) := by
  rw [P.adjX]
  change inner ℝ (P.X j ψ) (P.J i (P.Y k ψ)) = _
  have hx : P.J i (P.X j ψ) = P.X j (P.J i ψ) := by
    unfold J
    rw [← P.xy hij.symm, P.xx hij]
  rw [P.skew, hx, P.adjX]

lemma cross_zero (ψ : H) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    inner ℝ (P.X i (P.X j ψ)) (P.Y i (P.Y k ψ)) = 0 := by
  have hy : P.J i (P.Y k ψ) = P.Y k (P.J i ψ) := by
    unfold J
    rw [P.yy hik, P.xy hik]
  have h := P.cross ψ hij k
  rw [P.adjX] at h ⊢
  change inner ℝ (P.X j ψ) (P.J i (P.Y k ψ)) = _ at h ⊢
  rw [hy, ← P.adjY, ← P.xy hjk, real_inner_comm (P.J i ψ)] at h ⊢
  linarith

lemma pair_sq (hψ : ‖ψ‖ = 1) (hij : i ≠ j) :
    ‖P.pair ψ i j‖^2 = 2 + 2*P.z ψ i j := by
  unfold pair z
  rw [norm_add_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    P.isoX, P.isoX, P.isoY, P.isoY, P.cross ψ hij, real_inner_self_eq_norm_sq, hψ]
  unfold J
  ring

lemma pair_skew (ψ : H) (hij : i ≠ j) :
    P.J i (P.pair ψ i j) = -P.J j (P.pair ψ i j) := by
  conv => rhs; rw [pair, P.xx hij, P.yy hij]
  unfold J pair
  simp only [map_add, P.anti, P.sqY, map_neg, P.sqX]
  rw [P.xy hij, P.xy hij.symm]
  abel

/-- Bell positivity, obtained as a squared norm with the same z used in variance. -/
theorem bell (hψ : ‖ψ‖ = 1) (hg : P.Gram ψ g) (i j : V) :
    2*corr g i j ≤ 1 + P.z ψ i j := by
  by_cases hij : i = j
  · subst j
    unfold corr z
    rw [real_inner_self_eq_norm_sq, P.gram_unit hψ hg, P.isoJ, real_inner_self_eq_norm_sq, hψ]
    norm_num
  have h := sq_nonneg ‖P.J i ψ - P.J j ψ + P.J i (P.pair ψ i j)‖
  rw [norm_add_sq_real, norm_sub_sq_real, P.normJ, P.normJ, P.normJ, hψ,
    P.pair_sq hψ hij, inner_sub_left, P.isoJ, P.pair_skew ψ hij, inner_neg_right,
    P.isoJ, P.expectation hg] at h
  unfold z at *
  linarith only [h]

end Pauli
end QuantumXY
end
end

section
-- QuantumXY.Variance
/-! Squaring a weighted star and using Cauchy–Schwarz. Cross terms vanish
at different leaves. A repeated leaf contributes its ZZ correlation. -/
noncomputable section
namespace QuantumXY.Pauli

variable {V H R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup R] [InnerProductSpace ℝ R] (P : Pauli V H)
  {ψ : H} {g : V → R}

lemma pair_inner [DecidableEq V] (hψ : ‖ψ‖ = 1) (hg : P.Gram ψ g)
    {i j k : V} (hij : i ≠ j) (hik : i ≠ k) :
    inner ℝ (P.pair ψ i j) (P.pair ψ i k) =
      2 * inner ℝ (g j) (g k) + if k = j then 2 * P.z ψ i j else 0 := by
  by_cases h : k = j
  · subst k
    rw [if_pos rfl, real_inner_self_eq_norm_sq, P.pair_sq hψ hij,
      real_inner_self_eq_norm_sq, P.gram_unit hψ hg]
    ring
  · rw [if_neg h, hg j k]
    unfold pair
    rw [inner_add_left, inner_add_right, inner_add_right, P.isoX, P.isoY,
      P.cross_zero ψ hij hik (Ne.symm h), real_inner_comm (P.X i (P.X k ψ)) (P.Y i (P.Y j ψ)),
      P.cross_zero ψ hik hij h]
    ring

variable [Fintype V] (G : Graph V)

/-- The weighted local XY interaction applied to the state. -/
def star (ψ : H) (i : V) : H := ∑ j, G.q i j • P.pair ψ i j

lemma star_expectation (hg : P.Gram ψ g) (i : V) :
    inner ℝ ψ (P.star G ψ i) = -2 * G.localX g i := by
  simp only [star, inner_sum, real_inner_smul_right, P.expectation hg, Graph.localX,
    mean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The diagonal correction uses the square of the directed edge weight. -/
theorem star_sq (hψ : ‖ψ‖ = 1) (hg : P.Gram ψ g) (loopless : ∀ i, G.q i i = 0)
    (i : V) : ‖P.star G ψ i‖^2 = 2*G.localB g i + 2*G.localT (P.z ψ) i := by
  classical
  have hp : ∀ j k, G.q i j * (G.q i k * inner ℝ (P.pair ψ i j) (P.pair ψ i k)) =
      2 * (G.q i j * (G.q i k * inner ℝ (g j) (g k))) +
        if k = j then 2 * (G.q i j * (G.q i j * P.z ψ i j)) else 0 := by
    intro j k
    by_cases hj : i = j
    · subst j
      simp [loopless]
    by_cases hk : i = k
    · subst k
      simp [loopless, hj]
    rw [P.pair_inner hψ hg hj hk]
    split
    · subst k
      ring
    · ring
  unfold star Graph.localB Graph.nbr Graph.localT mean
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [sum_inner, real_inner_smul_left]
  simp only [inner_sum, real_inner_smul_right, Finset.mul_sum,
    hp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem variance (hψ : ‖ψ‖ = 1) (hg : P.Gram ψ g) (loopless : ∀ i, G.q i i = 0)
    (i : V) : (-2*G.localX g i)^2 ≤ 2*G.localB g i + 2*G.localT (P.z ψ) i := by
  have h := abs_real_inner_le_norm ψ (P.star G ψ i)
  rw [hψ, one_mul, P.star_expectation G hg] at h
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [sq_abs, P.star_sq G hψ hg loopless] at hs

/-- All the local quantum data follow from the spin relations and a Gram realization.
The only remaining nonlocal quantum input is the weighted spectral theorem. -/
theorem spin (hψ : ‖ψ‖ = 1) (hg : P.Gram ψ g) (loopless : ∀ i, G.q i i = 0)
    {m : ℝ} (spectral : ∀ keep : V → V → ℝ, (∀ i j, keep i j = keep j i) →
      (∀ i j, keep i j = 0 ∨ keep i j = 1) →
      G.arc (fun i j => keep i j * (2*corr g i j + P.z ψ i j - 1)) ≤ 2*m) :
    G.Spin g (P.z ψ) m := by
  refine ⟨P.gram_unit hψ hg, ?_, ?_, P.bell hψ hg, P.variance G hψ hg loopless, spectral⟩
  · intro i j
    unfold z
    rw [real_inner_comm]
  · intro i j
    have h := abs_real_inner_le_norm (P.J i ψ) (P.J j ψ)
    rw [P.normJ, P.normJ, hψ, one_mul, abs_le] at h
    unfold z
    linarith

end QuantumXY.Pauli
end
end

section
-- QuantumXY.Refined
/-! Parameters, vertex square and edge coefficients for the triplet comparison. -/
noncomputable section
namespace QuantumXY.Refined

def c : ℝ := 36/1000
def c0 : ℝ := 1/1000
def L : ℝ := 890/1000
def γ : ℝ := 74501/100000
def J : ℝ := 4*(1-c)
def ρ : ℝ := 416/1000
def δ : ℝ := 135/1000
def θ : ℝ := 1-δ
def α : ℝ := 9349/10000

/-- Capping the signed moment at the input correlation bounds the surplus
by (1-α)(1+t), even for nearly antipodal inputs. -/
def excess (F : ℝ → ℝ) (t : ℝ) : ℝ := 1 + min (F t) t - α*(1+t)

lemma excess_nonneg {F : ℝ → ℝ} (hf : Phase F) {t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1) :
    0 ≤ excess F t := by
  have h := QuantumXY.excess_nonneg hf ht ht'
  unfold QuantumXY.excess QuantumXY.α at h
  unfold excess α
  rcases le_total (F t) t with he | he
  · rw [min_eq_left he]
    linarith only [h, ht]
  · rw [min_eq_right he]
    linarith only [ht]

/-- The constant part of the second singlet estimate is collected in P.
Only the first estimate contributes to the coefficient of the local mean. -/
def P (y : ℝ) : ℝ := (1-c)*α*(1+y)^2-(γ-c+c0)*(1+y)-L*y
def B (y : ℝ) : ℝ := (2*γ-2*c0)*(1+y)-L*(1-y)
def center (y : ℝ) : ℝ := B y/(4*L)

/-- The entire remainder of the vertex square, scaled for one endpoint. -/
def credit (y : ℝ) : ℝ := 2*(P y-(B y)^2/(8*L))/(1+y)

theorem credit_eq (y : ℝ) (hy : 0 ≤ y) :
    credit y = 1904688279/8900000000*(1+y) - 822/1000 + L/(1+y) := by
  unfold credit P B c c0 α γ L
  field_simp
  ring

theorem credit_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ credit y := by
  rw [credit_eq y hy]
  apply le_of_mul_le_mul_right _ (show 0 < 1+y by positivity)
  rw [add_mul, div_mul_cancel₀ _ (by positivity : 1+y ≠ 0)]
  unfold L
  linarith only [sq_nonneg (y-92/100), sq_nonneg (y-921/1000)]

/-- The nonnegative contribution of an edge to the matching constraint. -/
def singlet (x z : ℝ) : ℝ := max 0 ((2*x+z-1)/2)

lemma singlet_bounds {x z : ℝ} (hb : 2*x ≤ 1+z) :
    0 ≤ singlet x z ∧ singlet x z ≤ max z 0 ∧ x ≤ (1-z)/2 + singlet x z := by
  unfold singlet
  have hr := le_max_right (0 : ℝ) ((2*x+z-1)/2)
  exact ⟨le_max_left _ _, max_le (le_max_right _ _) ((by linarith : (2*x+z-1)/2 ≤ z).trans
    (le_max_left _ _)), by linarith⟩

def price (y q : ℝ) : ℝ := 2*L/(1+y)*q
def scale (y : ℝ) : ℝ := 4*L/(1+y)

lemma scale_pos {y : ℝ} (hy : 0 ≤ y) : 0 < scale y := by
  unfold scale L
  positivity

end QuantumXY.Refined
end
end

section
-- QuantumXY.Pairing
/-! The coefficients and the series identity of the absolute angular moment. -/
noncomputable section
namespace QuantumXY

/-- Mean absolute cosine under the density proportional to cos^(2k). -/
def absCoeff : ℕ → ℝ
  | 0 => 2/Real.pi
  | k+1 => absCoeff k * (1 + 1/((2*(k : ℝ)+1)*(2*(k : ℝ)+3)))

/-- Absolute phase identity from the polar integral in the paper. -/
def AbsPhase (H : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, -1 ≤ t → t ≤ 1 →
    HasSum (fun k : ℕ => (absCoeff (k+1)-absCoeff k) * t^(2*(k+1))) (H t - 2/Real.pi)

end QuantumXY
end
end

section
-- QuantumXY.Series
/-! Explicit angular functions. Wallis' product normalizes both coefficient
sequences, so the two series converge even at ±1. -/
noncomputable section
namespace QuantumXY

open Filter Real.Wallis
open scoped Topology

private lemma partial_coeff (n : ℕ) :
    ∑ i ∈ Finset.range n, coeff i = 4*(n : ℝ)*(n+1)*coeff n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, coeff]
    push_cast
    field_simp
    ring

private lemma wallis_coeff (n : ℕ) :
    (2*(n : ℝ)+1)*(n+1)*W n*coeff n = 1 := by
  induction n with
  | zero => norm_num [W, coeff]
  | succ n ih =>
    rw [W_succ, coeff]
    push_cast
    conv_rhs => rw [← ih]
    field_simp
    ring

/-- The signed angular coefficients sum to one, including the factor π/4. -/
theorem signed_sum : HasSum (fun n => Real.pi/4*coeff n) 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => by have := coeff_pos i; positivity) _).mpr
  have h := ((tendsto_natCast_div_add_atTop (1/2 : ℝ)).const_mul (Real.pi/2)).div
    tendsto_W_nhds_pi_div_two (by positivity)
  rw [mul_one, div_self (by positivity : Real.pi/2 ≠ 0)] at h
  refine h.congr (fun n => ?_)
  rw [← Finset.mul_sum, partial_coeff]
  have hw := W_pos n
  simp only [Pi.div_apply]
  field_simp
  linarith only [congrArg (fun r : ℝ => n * r) (wallis_coeff n)]

lemma wallis_abs (n : ℕ) : absCoeff n = 2/Real.pi*W n := by
  induction n with
  | zero => simp [absCoeff, W]
  | succ n ih =>
    rw [absCoeff, ih, W_succ]
    field_simp
    ring

private lemma abs_step (n : ℕ) : 0 ≤ absCoeff (n+1)-absCoeff n := by
  rw [absCoeff, wallis_abs n]
  have := W_pos n
  rw [mul_add, mul_one, add_sub_cancel_left]
  positivity

theorem abs_sum : HasSum (fun n => absCoeff (n+1)-absCoeff n) (1-2/Real.pi) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg abs_step _).mpr
  have h := (tendsto_W_nhds_pi_div_two.const_mul (2/Real.pi)).sub_const (2/Real.pi)
  rw [show 2/Real.pi * (Real.pi/2) = 1 by field_simp] at h
  refine h.congr (fun n => ?_)
  rw [Finset.sum_range_sub, wallis_abs, absCoeff]

def signedMoment (t : ℝ) : ℝ := ∑' k : ℕ, Real.pi/4 * coeff k * t^(2*k+1)
def absoluteMoment (t : ℝ) : ℝ :=
  2/Real.pi + ∑' k : ℕ, (absCoeff (k+1)-absCoeff k) * t^(2*(k+1))

private lemma norm_term {t b : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1) (hb : 0 ≤ b) (n : ℕ) :
    ‖b*t^n‖ ≤ b := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb, abs_pow]
  exact mul_le_of_le_one_right hb (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨ht, ht'⟩))

theorem signed_phase : Phase signedMoment where
  series t ht ht' := (signed_sum.summable.of_norm_bounded
    (f := fun k => Real.pi/4 * coeff k * t^(2*k+1))
    (fun k => norm_term ht ht' (by have := coeff_pos k; positivity) _)).hasSum
  one := by simp only [signedMoment, one_pow, mul_one, signed_sum.tsum_eq]

theorem absolute_phase : AbsPhase absoluteMoment := by
  intro t ht ht'
  unfold absoluteMoment
  rw [add_sub_cancel_left]
  exact (abs_sum.summable.of_norm_bounded
    (f := fun k => (absCoeff (k+1)-absCoeff k)*t^(2*(k+1)))
    (fun k => norm_term ht ht' (abs_step k) _)).hasSum

end QuantumXY
end
end

section
-- QuantumXY.MatchingGain
/-! Two matching contributions to the normalized lower bound. -/
noncomputable section
namespace QuantumXY.Refined

def S (σ : ℝ) : ℝ := J*ρ*σ + 8*(c-c0)

variable {V R : Type*} [Fintype V] [NormedAddCommGroup R] [InnerProductSpace ℝ R] (G : Graph V)

def lower (v : V → R) (m M : ℝ) : ℝ :=
  (1-c)*(α*(1+G.arc (corr v))+θ*G.arc (fun i j => excess signedMoment (corr v i j))+M)
    +c*(1+2*m)

end QuantumXY.Refined
end
end

section
-- QuantumXY.Menu
/-! A rational choice of retention factors made before drawing the finite words. -/
noncomputable section
namespace QuantumXY.Refined

def unitCost (s t : ℝ) : ℝ := α*(1+t)-1+s*(1-t)/4
def charge (s t : ℝ) : ℝ := s * unitCost s t

def lossK (k : Fin 270) : ℝ := 2*(k.val:ℝ)^2/(1000000+(k.val:ℝ)^2)
def boostK (k : Fin 270) : ℝ := 2000*(k.val:ℝ)/(1000000+(k.val:ℝ)^2)

lemma lossK_bounds (k : Fin 270) : 0 ≤ lossK k ∧ lossK k ≤ δ := by
  have hh : (k.val:ℝ) ≤ 269 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hs := pow_le_pow_left₀ (by positivity) hh 2
  unfold lossK δ
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith only [hs])⟩

lemma boostK_bounds (k : Fin 270) : 0 ≤ boostK k ∧ boostK k ≤ 1 := by
  unfold boostK
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr
    (by linarith only [sq_nonneg ((k.val:ℝ)-1000)])⟩

def bid (k : Fin 270) (t q r y v : ℝ) : ℝ :=
  boostK k * (Cert.curve t + 7/10 * lossK k * (1-t^2)) -
    (charge (lossK k) y/q + charge (lossK k) v/r - 2*charge (lossK k) t)

def score (t q r y v : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k => bid k t q r y v)

lemma bid_le (k : Fin 270) (t q r y v : ℝ) : bid k t q r y v ≤ score t q r y v :=
  Finset.le_sup' (fun k => bid k t q r y v) (Finset.mem_univ _)

theorem score_nonneg (t q r y v : ℝ) : 0 ≤ score t q r y v := by
  simpa [bid, boostK, lossK, charge] using bid_le 0 t q r y v

theorem curve_le {t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1) : Cert.curve t ≤ absoluteMoment t := by
  have hs := sum_le_hasSum (Finset.range 5) (fun k _ =>
    mul_nonneg (show 0 ≤ absCoeff (k+1)-absCoeff k by
      rw [absCoeff, wallis_abs k, mul_add, mul_one, add_sub_cancel_left]
      have := Real.Wallis.W_pos k
      positivity)
      (by rw [pow_mul]; positivity : 0 ≤ t^(2*(k+1)))) (absolute_phase t ht ht')
  norm_num [Finset.sum_range_succ, absCoeff] at hs
  have hp : (6366197 : ℝ)/10000000 ≤ 2/Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_d20])
  unfold Cert.curve
  linarith only [hs, mul_le_mul_of_nonneg_right hp
    (by positivity : 0 ≤ 1+t^2/3+4*t^4/45+64*t^6/1575+256*t^8/11025+16384*t^10/1091475)]

end QuantumXY.Refined
end
end

section
-- QuantumXY.TentProfile
/-! Three physical profiles with the same one-site expectations. -/
noncomputable section
namespace QuantumXY.Refined

def mixRate (k : Fin 270) (b : ℝ) : ℝ := (1-lossK k) * (1+b^2)/(1-b^2)
def mixGain (k : Fin 270) (b D : ℝ) : ℝ :=
  mixRate k b*(2*b/(1+b^2))*|D|+(1-mixRate k b)*(2-D)
def tentGain (k : Fin 270) (D : ℝ) : ℝ :=
  max (boostK k*|D|) (max (mixGain k ((k.val:ℝ)/2000) D) (mixGain k 0 D))

lemma menu_bounds (k : Fin 270) :
    0 ≤ (k.val:ℝ)/1000 ∧ (k.val:ℝ)/1000 ≤ 269/1000 := by
  have hh : (k.val:ℝ) ≤ 269 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  constructor <;> [positivity; linarith]

private lemma retention (k : Fin 270) :
    1-lossK k = (1-((k.val:ℝ)/1000)^2)/(1+((k.val:ℝ)/1000)^2) := by
  unfold lossK
  field_simp
  ring

lemma mixRate_bounds (k : Fin 270) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ (k.val:ℝ)/1000) :
    0 ≤ mixRate k b ∧ mixRate k b ≤ 1 := by
  obtain ⟨hl,hu⟩ := menu_bounds k
  have hm := pow_le_pow_left₀ hb hb' 2
  have hd : 0 < 1-((k.val:ℝ)/1000)^2 := by nlinarith
  have hn : 0 < 1-b^2 := by linarith
  rw [mixRate, retention, div_mul_eq_mul_div]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hn, div_le_iff₀ (by positivity)]
  linarith

lemma mixRate_self (k : Fin 270) : mixRate k ((k.val:ℝ)/1000) = 1 := by
  obtain ⟨hl,hu⟩ := menu_bounds k
  have hd : 0 < 1-((k.val:ℝ)/1000)^2 := by nlinarith
  rw [mixRate, retention, div_mul_cancel₀ _ (by positivity), div_self hd.ne']

lemma mixGain_self (k : Fin 270) (D : ℝ) :
    mixGain k ((k.val:ℝ)/1000) D = boostK k*|D| := by
  rw [mixGain, mixRate_self, one_mul, sub_self, zero_mul, add_zero, boostK]
  congr 1
  field_simp
  ring

private lemma mixGain_lipschitz (k : Fin 270) {b : ℝ} (hb : 0 ≤ b)
    (hb' : b ≤ (k.val:ℝ)/1000) (x y : ℝ) :
    |mixGain k b x - mixGain k b y| ≤ |x-y| := by
  obtain ⟨hr,hs⟩ := mixRate_bounds k hb hb'
  have hc : 2*b/(1+b^2) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (1-b)])
  rw [show mixGain k b x - mixGain k b y =
      mixRate k b * (2*b/(1+b^2))*(|x|-|y|) - (1-mixRate k b)*(x-y) by unfold mixGain; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul (1-mixRate k b), abs_of_nonneg (sub_nonneg.mpr hs),
    abs_of_nonneg (by positivity : 0 ≤ mixRate k b * (2*b/(1+b^2)))]
  have he := mul_le_mul (mul_le_of_le_one_right hr hc) (abs_abs_sub_abs_le_abs_sub x y)
    (by positivity) hr
  linarith

theorem tentGain_lipschitz (k : Fin 270) (x y : ℝ) : |tentGain k x - tentGain k y| ≤ |x-y| := by
  have one (x y : ℝ) : tentGain k x ≤ tentGain k y + |x-y| := by
    have row {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ (k.val:ℝ)/1000) :
        mixGain k b x ≤ mixGain k b y + |x-y| := by
      linarith only [(abs_le.mp (mixGain_lipschitz k hb hb' x y)).2]
    have hm := (menu_bounds k).1
    unfold tentGain
    rw [← mixGain_self, ← mixGain_self, ← max_add_add_right, ← max_add_add_right]
    exact max_le_max (row hm le_rfl) (max_le_max (row (by positivity) (by linarith))
      (row le_rfl hm))
  have h := one y x
  rw [abs_sub_comm y x] at h
  exact abs_le.mpr ⟨by linarith, by linarith [one x y]⟩

theorem tentGain_bounds (k : Fin 270) {d : ℝ} (hd : |d| ≤ 1) :
    0 ≤ tentGain k d ∧ tentGain k d ≤ 1 := by
  obtain ⟨hl,hu⟩ := boostK_bounds k
  have hn := (menu_bounds k).1
  have hm := (menu_bounds k).2
  have row {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ (k.val:ℝ)/2000) : mixGain k b d ≤ 1 := by
    obtain ⟨hr,hs⟩ := mixRate_bounds k hb (by linarith)
    have ht : 1-lossK k ≤ mixRate k b := by
      have hh := (lossK_bounds k).2
      unfold δ at hh
      rw [mixRate, le_div_iff₀ (by nlinarith : 0 < 1-b^2)]
      nlinarith [mul_nonneg (show 0 ≤ 1-lossK k by linarith) (sq_nonneg b)]
    have hi : 2*b/(1+b^2) ≤ 3/10 :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    have hj := mul_le_mul ((mul_le_of_le_one_left (by positivity : 0 ≤ 2*b/(1+b^2)) hs).trans hi)
      hd (abs_nonneg d) (show (0:ℝ) ≤ 3/10 by norm_num)
    have he := mul_le_mul_of_nonneg_left (show 2-d ≤ 3 by linarith only [(abs_le.mp hd).1])
      (sub_nonneg.mpr hs)
    have hh := (lossK_bounds k).2
    unfold δ at hh
    unfold mixGain
    linarith only [hj,he,ht,hh]
  exact ⟨le_max_of_le_left (mul_nonneg hl (abs_nonneg _)),
    max_le ((mul_le_of_le_one_left (abs_nonneg d) hu).trans hd)
      (max_le (row (by positivity) le_rfl) (row le_rfl (by positivity)))⟩

lemma tentGain_cont (k : Fin 270) : Continuous (tentGain k) := by
  unfold tentGain mixGain
  fun_prop

end QuantumXY.Refined
end
end

section
-- QuantumXY.Angle
/-! Absolute moments of a uniform planar direction. -/
noncomputable section
namespace QuantumXY.Gaussian
open Real MeasureTheory Set

def circle (n : ℕ) := 2 / π * ∫ θ in (0 : ℝ)..π/2, cos θ ^ n

lemma circle_zero : circle 0 = 1 := by
  simp [circle]

lemma circle_one : circle 1 = 2/π := by
  simp [circle]

lemma circle_step (n : ℕ) :
    circle (n+2) = ((n:ℝ)+1)/(n+2)*circle n := by
  unfold circle
  rw [integral_cos_pow n]
  simp only [cos_pi_div_two,zero_pow (Nat.succ_ne_zero n),zero_mul,sin_zero,mul_zero,
    sub_zero,zero_div,zero_add]
  ring

lemma circle_eq (n : ℕ) :
    (∫ θ in Ioo (-π) π, |cos θ| ^ n) = 2*π*circle n := by
  let f := fun θ : ℝ => |cos θ| ^ n
  have hc : Continuous f := by unfold f; fun_prop
  have hi := hc.intervalIntegrable (μ := volume)
  have he : (∫ θ in (-π)..0, f θ) = ∫ θ in (0 : ℝ)..π, f θ := by
    simpa [f] using (intervalIntegral.integral_comp_neg (a := 0) (b := π) f).symm
  have hr : (∫ θ in π/2..π, f θ) = ∫ θ in (0 : ℝ)..π/2, f θ := by
    simpa only [f,Real.cos_pi_sub,abs_neg,sub_zero,show π-π/2 = π/2 by ring] using
      (intervalIntegral.integral_comp_sub_left (a := 0) (b := π/2) f π).symm
  have hq : (∫ θ in (0 : ℝ)..π/2, f θ) = ∫ θ in (0 : ℝ)..π/2, cos θ ^ n := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le (by positivity : 0 ≤ π/2)] at hθ
    exact congrArg (· ^ n) (abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
      ⟨le_trans (by linarith [Real.pi_pos]) hθ.1,hθ.2⟩))
  change (∫ θ in Ioo (-π) π, f θ) = _
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] :
    -π ≤ π),← intervalIntegral.integral_add_adjacent_intervals (hi (-π) 0) (hi 0 π),he,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (π/2)) (hi (π/2) π),hr,hq]
  unfold circle
  field_simp
  ring

end QuantumXY.Gaussian
end
end

section
-- QuantumXY.TentShape
/-! A geometric-mean estimate for the two opposite halves of a profile increment. -/
noncomputable section
namespace QuantumXY.Gaussian
open Real MeasureTheory Set

def wedge (L x : ℝ) : ℝ := max 0 (1 - |x|/L + (|x|-x)/2)
def paired (L x : ℝ) : ℝ := √(wedge L x * wedge L (-x))

lemma wedge_nonneg (L x : ℝ) : 0 ≤ wedge L x := le_max_left _ _

lemma wedge_cont (L : ℝ) : Continuous (wedge L) := by
  unfold wedge
  fun_prop

lemma paired_cont (L : ℝ) : Continuous (paired L) :=
  ((wedge_cont L).mul ((wedge_cont L).comp continuous_neg)).sqrt

lemma wedge_le {L : ℝ} (hl : 0 < L) (hu : L ≤ 1) (x : ℝ) : wedge L x ≤ 1 := by
  apply max_le zero_le_one
  have he : |x| ≤ |x|/L :=
    (le_div_iff₀ hl).mpr (mul_le_of_le_one_right (abs_nonneg x) hu)
  linarith only [he,neg_le_abs x]

lemma paired_le {L : ℝ} (hl : 0 < L) (hu : L ≤ 1) (x : ℝ) : paired L x ≤ 1 := by
  rw [paired, Real.sqrt_le_iff]
  exact ⟨zero_le_one, by simpa using
    (mul_le_mul (wedge_le hl hu x) (wedge_le hl hu (-x)) (wedge_nonneg _ _) zero_le_one)⟩

lemma paired_neg (L x : ℝ) : paired L (-x) = paired L x := by rw [paired,neg_neg,mul_comm,paired]

private def geom (y : ℝ) : ℝ := 1 + 17/20*y + (17/20*y)^2
private def minorant (L y : ℝ) : ℝ := (1-y)*(1 + L*y/2 * geom y)

private lemma minorant_sq {L y : ℝ} (hl : 0 ≤ L) (hu : L ≤ 3/5)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    minorant L y ^ 2 ≤ (1-y)*(1-y+L*y) := by
  have hr : 0 ≤ geom y := by unfold geom; positivity
  have hr' : (1-y)*geom y + 3/20*y*geom y ≤ 1 := by
    unfold geom
    linarith only [show 0 ≤ y^3 by positivity]
  have hr'' : (1-y)*geom y ≤ 1 := by linarith only [hr', mul_nonneg hy hr]
  have hg : (1-y)*geom y + L*y/4*geom y*((1-y)*geom y) ≤ 1 := by
    have hi := mul_le_of_le_one_right (by positivity : 0 ≤ L*y/4*geom y) hr''
    linarith only [hi, hr', mul_le_mul_of_nonneg_right hu (mul_nonneg hy hr)]
  have he := mul_le_mul_of_nonneg_left hg
    (show 0 ≤ (1-y)*(L*y) from mul_nonneg (sub_nonneg.mpr hy') (by positivity))
  unfold minorant
  linarith only [he]

private lemma minorant_le {L y : ℝ} (hl : 0 < L) (hu : L ≤ 3/5)
    (hy : 0 ≤ y) (hy' : y ≤ 1) : minorant L y ≤ paired L (sin (L*y)) := by
  have hs : 0 ≤ sin (L*y) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by nlinarith [Real.pi_gt_three])
  have ht := Real.sin_le (by positivity : 0 ≤ L*y)
  have he : sin (L*y)/L ≤ y := (div_le_iff₀ hl).mpr (by linarith)
  have hf : 1-y ≤ wedge L (sin (L*y)) := by
    apply le_max_of_le_right
    rw [abs_of_nonneg hs]
    linarith
  have hg : 1-y+L*y ≤ wedge L (-sin (L*y)) := by
    apply le_max_of_le_right
    rw [abs_neg,abs_of_nonneg hs]
    have hmul := mul_le_mul_of_nonneg_right he (show 0 ≤ 1-L by linarith)
    have hd := div_mul_cancel₀ (sin (L*y)) hl.ne'
    linarith only [hmul,hd]
  exact Real.le_sqrt_of_sq_le ((minorant_sq hl.le hu hy hy').trans
    (mul_le_mul hf hg (add_nonneg (sub_nonneg.mpr hy') (by positivity)) (wedge_nonneg _ _)))

private lemma minorant_int (L : ℝ) :
    (∫ y in (0:ℝ)..1, minorant L y) = (1 + 2189/8000*L)/2 := by
  have he : minorant L = fun y =>
      1 + (L/2-1)*y^1 + (-3*L/40)*y^2 + (-51*L/800)*y^3 + (-289*L/800)*y^4 := by
    funext y
    unfold minorant geom
    ring
  rw [he]
  repeat' rw [intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, integral_pow, integral_one]
    norm_num
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

lemma paired_int {L : ℝ} (hl : 0 < L) (hu : L ≤ 3/5) :
    L*(1 + 2189/8000*L)/2 ≤ ∫ θ in (0:ℝ)..π/2, paired L (cos θ) := by
  have h := (show Continuous (fun x : ℝ => paired L (sin x)) from
    (paired_cont L).comp continuous_sin).intervalIntegrable (μ := volume)
  have ht := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1)
    zero_le_one ((by unfold minorant geom; fun_prop : Continuous (minorant L)).intervalIntegrable _ _)
    (((paired_cont L).comp (show Continuous (fun y => sin (L*y)) by fun_prop)).intervalIntegrable _ _)
    (fun _ hy => minorant_le hl hu hy.1 hy.2)
  have hm := mul_le_mul_of_nonneg_left ht hl.le
  have scale := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := 1) (fun x => paired L (sin x)) L
  simp only [mul_zero,mul_one,smul_eq_mul] at scale
  simp only [Function.comp_apply] at hm
  rw [minorant_int,scale] at hm
  have hr : 0 ≤ ∫ θ in L..π/2, paired L (sin θ) :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_gt_three]) (fun x _ => Real.sqrt_nonneg _)
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := π/2)
    (fun x => paired L (sin x)) (π/2)
  simp only [Real.sin_pi_div_two_sub, sub_zero,sub_self] at he
  rw [he, ← intervalIntegral.integral_add_adjacent_intervals (h 0 L) (h L (π/2))]
  linarith only [hm,hr]

end QuantumXY.Gaussian
end
end

section
-- QuantumXY.TentCoefficients
/-! The two adjacent profile differences are scaled wedges. Their
integrated lower bounds give a common coefficient on the entire menu. -/
noncomputable section
namespace QuantumXY.Refined
open Gaussian

def width₀ (u : ℝ) : ℝ := 2*u/(2+u)
def width₁ (u : ℝ) : ℝ := 6*u/((1+u)*(2+u))
def height₀ (u : ℝ) : ℝ := 4*u^2*(1-u^2)/((1+u^2)*(4-u^2))
def height₁ (u : ℝ) : ℝ := 12*u^2/((1+u^2)*(4-u^2))

lemma windows {u : ℝ} (hl : 0 < u) (hu : u ≤ 269/1000) :
    0 < width₀ u ∧ width₀ u ≤ width₁ u ∧ width₁ u ≤ 3/5 ∧
    0 ≤ height₀ u ∧ 0 ≤ height₁ u := by
  have hn : 0 < 4-u^2 := by nlinarith
  have hm : 0 < 1-u^2 := by nlinarith
  unfold width₀ width₁ height₀ height₁
  refine ⟨by positivity, ?_, ?_, by positivity, by positivity⟩
  · field_simp
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (u-269/1000)]

private lemma inc_low (k : Fin 270) (x : ℝ) {u : ℝ} (he : u = (k.val:ℝ)/1000)
    (hl : 0 < u) (hu : u ≤ 269/1000) :
    mixGain k 0 x - mixGain k ((k.val:ℝ)/2000) x =
      height₀ u * (1 - |x|/width₀ u + (|x|-x)/2) := by
  have hd : 0 < 4-u^2 := by nlinarith
  have hg : (k.val:ℝ)/2000 = u/2 := by linarith only [he]
  have hb : lossK k = 2*u^2/(1+u^2) := by rw [he,lossK]; field_simp; ring
  rw [hg]
  unfold mixGain mixRate height₀ width₀
  rw [hb, show 1 - (u/2)^2 = (4-u^2)/4 by ring]
  norm_num
  field_simp [hd.ne']
  ring

private lemma inc_high (k : Fin 270) (x : ℝ) {u : ℝ} (he : u = (k.val:ℝ)/1000)
    (hl : 0 < u) (hu : u ≤ 269/1000) :
    mixGain k ((k.val:ℝ)/2000) x - boostK k*|x| =
      height₁ u * (1 - |x|/width₁ u + (|x|-x)/2) := by
  have hd : 0 < 4-u^2 := by nlinarith
  have hg : (k.val:ℝ)/2000 = u/2 := by linarith only [he]
  have hb : lossK k = 2*u^2/(1+u^2) := by rw [he,lossK]; field_simp; ring
  have hc : boostK k = 2*u/(1+u^2) := by rw [he,boostK]; field_simp; ring
  rw [hg,hc]
  unfold mixGain mixRate height₁ width₁
  rw [hb, show 1 - (u/2)^2 = (4-u^2)/4 by ring]
  field_simp [hd.ne']
  ring

lemma wedges_le (k : Fin 270) (x : ℝ) {u : ℝ} (he : u = (k.val:ℝ)/1000)
    (hl : 0 < u) (hu : u ≤ 269/1000) :
    boostK k*|x| + height₁ u * wedge (width₁ u) x + height₀ u * wedge (width₀ u) x ≤
      tentGain k x := by
  obtain ⟨ha,hb,_,_,_⟩ := windows hl hu
  have hi := inc_low k x he hl hu
  have hj := inc_high k x he hl hu
  have hm := div_le_div_of_nonneg_left (abs_nonneg x) ha hb
  unfold wedge tentGain
  by_cases hs : 0 ≤ 1 - |x|/width₀ u + (|x|-x)/2
  · rw [max_eq_right (show 0 ≤ 1 - |x|/width₁ u + (|x|-x)/2 by linarith only [hs,hm]),
      max_eq_right hs]
    exact le_max_of_le_right (le_max_of_le_right (by linarith only [hi,hj]))
  rw [max_eq_left (not_le.mp hs).le,mul_zero,add_zero]
  rcases le_total 0 (1 - |x|/width₁ u + (|x|-x)/2) with h | h
  · rw [max_eq_right h]
    exact le_max_of_le_right (le_max_of_le_left (by linarith only [hj]))
  rw [max_eq_left h,mul_zero,add_zero]
  exact le_max_left _ _

private lemma polynomial {u : ℝ} (hl : 0 < u) (hu : u ≤ 269/1000) :
    11/5 * (4-u^2)*(2+u)^2*(1+u)^2 ≤
      (1+u^2)*((1-u^2)*2*(2+u+2*(2189/8000)*u)*(1+u)^2 +
        18*((2+u)*(1+u)+6*(2189/8000)*u)) := by
  have h2 := mul_le_mul_of_nonneg_left hu hl.le
  have h3 := mul_nonneg (sq_nonneg (u-269/1000))
    (show 0 ≤ u+2*(269/1000) by positivity)
  have h4 := mul_nonneg (sq_nonneg (u-269/1000))
    (show 0 ≤ u^2+2*(269/1000)*u+3*(269/1000)^2 by positivity)
  linarith only [hu,h2,h3,h4,show 0 ≤ u^5 by positivity,
    pow_le_pow_left₀ hl.le hu 6,pow_le_pow_left₀ hl.le hu 7]

lemma area (k : Fin 270) {u : ℝ} (he : u = (k.val:ℝ)/1000)
    (hl : 0 < u) (hu : u ≤ 269/1000) :
    boostK k * (7/10 * lossK k) ≤
      height₁ u * (width₁ u * (1 + 2189/8000*width₁ u)/Real.pi) +
      height₀ u * (width₀ u * (1 + 2189/8000*width₀ u)/Real.pi) := by
  have hd : 0 < 4-u^2 := by nlinarith
  have hb : lossK k = 2*u^2/(1+u^2) := by rw [he,lossK]; field_simp; ring
  have hc : boostK k = 2*u/(1+u^2) := by rw [he,boostK]; field_simp; ring
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, le_div_iff₀ Real.pi_pos]
  rw [hb,hc]
  refine le_trans (mul_le_mul_of_nonneg_left
    (show Real.pi ≤ 22/7 by linarith [Real.pi_lt_d20]) (by positivity)) ?_
  unfold height₁ width₁ height₀ width₀
  field_simp
  linarith only [polynomial hl hu]

end QuantumXY.Refined
end
end

section
-- QuantumXY.Gaussian
/-! The standard complex Gaussian used for the common random projection.
Adapted from the Gaussian measure and radial integrals in
`Grothe/Upper/Rounding/GaussianCore.lean` so this package needs only Mathlib.
Each real component has variance one half, which cancels on normalization. -/
namespace QuantumXY.Gaussian
open MeasureTheory ProbabilityTheory Complex Real Set Finset
open scoped Real ComplexConjugate InnerProductSpace NNReal ENNReal Nat
noncomputable section

abbrev gauss2 : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

def stdGaussian (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance (d : ℕ) : IsProbabilityMeasure (stdGaussian d) := by unfold stdGaussian; infer_instance

lemma gaussianPDFReal_mul (x y : ℝ) :
    gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y = (2 * π)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have h : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [← h, show -(x ^ 2 + y ^ 2) / 2 = -x ^ 2 / 2 + -y ^ 2 / 2 by ring, Real.exp_add]; ring

lemma integral_gauss2_eq (F : ℝ × ℝ → ℝ) :
    ∫ p, F p ∂gauss2 = ∫ p : ℝ × ℝ, gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2 * F p := by
  rw [gauss2, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    MeasureTheory.prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top),
    ← Measure.volume_eq_prod]
  congr 1; ext p
  rw [ENNReal.toReal_mul, toReal_gaussianPDF, toReal_gaussianPDF, smul_eq_mul]

def toC (x : Fin 2 → ℝ) : ℂ := ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) / ((√2 : ℝ) : ℂ)

lemma continuous_toC : Continuous toC := by unfold toC; fun_prop

lemma measurable_toC : Measurable toC := continuous_toC.measurable

def gaussC : Measure ℂ := (stdGaussian 2).map toC

instance : IsProbabilityMeasure gaussC :=
  ⟨by rw [gaussC, Measure.map_apply measurable_toC MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

abbrev mu2 : Measure (ℂ × ℂ) := gaussC.prod gaussC

def toC' (p : ℝ × ℝ) : ℂ := ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) / ((√2 : ℝ) : ℂ)

lemma measurable_toC' : Measurable toC' := by unfold toC'; fun_prop

lemma gaussC_eq_map_gauss2 : gaussC = gauss2.map toC' := by
  have e : gauss2 = (stdGaussian 2).map MeasurableEquiv.finTwoArrow :=
    (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq.symm
  rw [gaussC, e, Measure.map_map measurable_toC' MeasurableEquiv.finTwoArrow.measurable]
  congr 1

lemma dual_complex_apply (L : StrongDual ℝ ℂ) (z : ℂ) :
    L z = z.re * L 1 + z.im * L Complex.I := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [map_add, show (z.re : ℂ) = z.re • (1 : ℂ) by simp,
    show (z.im : ℂ) * Complex.I = z.im • Complex.I by simp, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]

private def toCL : (Fin 2 → ℝ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := toC
      map_add' := fun x y => by simp [toC]; ring
      map_smul' := fun a x => by simp [toC]; ring }

private lemma charFunDual_real (L : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 1) L = Complex.exp (-((L 1 : ℝ) : ℂ) ^ 2 / 2) := by
  rw [charFunDual_eq_charFun_map_one, gaussianReal_map_continuousLinearMap, charFun_gaussianReal]
  simp [Real.toNNReal_of_nonneg (sq_nonneg (L 1)), neg_div]

lemma charFunDual_gaussC (L : StrongDual ℝ ℂ) :
    charFunDual gaussC L = Complex.exp (-(((L 1) ^ 2 + (L Complex.I) ^ 2 : ℝ) : ℂ) / 4) := by
  change charFunDual ((stdGaussian 2).map toCL) L = _
  rw [charFunDual_map, stdGaussian, charFunDual_pi, Fin.prod_univ_two,
    charFunDual_real, charFunDual_real, ← Complex.exp_add]
  have hs : (2 : ℝ)⁻¹ * √2 = (√2)⁻¹ := by
    field_simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h0 : (L.comp toCL |>.comp (.single ℝ (fun _ : Fin 2 => ℝ) 0)) 1 = L 1 / √2 := by
    change L (toC (Pi.single 0 1)) = _
    rw [dual_complex_apply]
    simp [toC, div_eq_mul_inv, mul_comm, hs]
  have h1 : (L.comp toCL |>.comp (.single ℝ (fun _ : Fin 2 => ℝ) 1)) 1 = L Complex.I / √2 := by
    change L (toC (Pi.single 1 1)) = _
    rw [dual_complex_apply]
    simp [toC, div_eq_mul_inv, mul_comm, hs]
  rw [h0, h1]
  congr 1
  have hs2 : (((√2 : ℝ) : ℂ) ^ 2) = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  push_cast
  rw [div_pow, div_pow, hs2]
  ring

private def rotCL (c : ℂ) : ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => c * z
      map_add' := fun x y => by ring
      map_smul' := fun r x => by simp; ring }

theorem map_rot_gaussC (c : ℂ) (hc : ‖c‖ = 1) : gaussC.map (fun z => c * z) = gaussC := by
  change gaussC.map (rotCL c) = gaussC
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_map, charFunDual_gaussC, charFunDual_gaussC]
  simp only [ContinuousLinearMap.comp_apply, rotCL,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, mul_one]
  have hn : c.re ^ 2 + c.im ^ 2 = 1 := by
    have h0 : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq, hc, one_pow]
    rw [Complex.normSq_apply] at h0; linarith
  have he : (L c) ^ 2 + (L (c * Complex.I)) ^ 2 = (L 1) ^ 2 + (L Complex.I) ^ 2 := by
    rw [dual_complex_apply L c, dual_complex_apply L (c * Complex.I)]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      zero_sub, add_zero]
    linear_combination ((L 1) ^ 2 + (L Complex.I) ^ 2) * hn
  congr 1; push_cast
  have heC : (L c : ℂ) ^ 2 + (L (c * Complex.I) : ℂ) ^ 2 =
      (L 1 : ℂ) ^ 2 + (L Complex.I : ℂ) ^ 2 := by exact_mod_cast he
  linear_combination -(1 / 4 : ℂ) * heC

theorem integral_rot_gaussC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℂ)
    (hc : ‖c‖ = 1) (f : ℂ → E) : ∫ z, f (c * z) ∂gaussC = ∫ z, f z ∂gaussC := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  let e : ℂ ≃ᵐ ℂ :=
    { toFun := fun z => c * z, invFun := fun z => c⁻¹ * z,
      left_inv := fun z => by simp [hc0], right_inv := fun z => by simp [hc0],
      measurable_toFun := measurable_const.mul measurable_id,
      measurable_invFun := measurable_const.mul measurable_id }
  have := integral_map_equiv e f (μ := gaussC)
  rw [show (⇑e) = fun z => c * z from rfl, map_rot_gaussC c hc] at this
  exact this.symm

theorem integral_gaussC_eq_volume (F : ℂ → ℝ) (hF : Measurable F) :
    ∫ z, F z ∂gaussC = ∫ z : ℂ, (π⁻¹ * Real.exp (-Complex.normSq z)) * F z := by
  rw [gaussC_eq_map_gauss2, integral_map measurable_toC'.aemeasurable hF.aestronglyMeasurable,
    integral_gauss2_eq]
  have e2 : ∫ p : ℝ × ℝ, gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2 * F (toC' p)
      = ∫ z : ℂ, gaussianPDFReal 0 1 z.re * gaussianPDFReal 0 1 z.im * F (toC' (z.re, z.im)) := by
    rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
    rfl
  rw [e2]
  have e3 := Measure.integral_comp_smul (μ := (volume : Measure ℂ))
    (fun z : ℂ => gaussianPDFReal 0 1 z.re * gaussianPDFReal 0 1 z.im * F (toC' (z.re, z.im))) √2
  rw [Complex.finrank_real_complex] at e3
  have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hs] at e3
  have e4 : ∀ w : ℂ, gaussianPDFReal 0 1 ((√2 : ℝ) • w).re * gaussianPDFReal 0 1 ((√2 : ℝ) • w).im
      * F (toC' (((√2 : ℝ) • w).re, ((√2 : ℝ) • w).im))
      = (2 * π)⁻¹ * Real.exp (-Complex.normSq w) * F w := by
    intro w
    have h2 : (√2 : ℝ) ≠ 0 := by positivity
    have ht : toC' (((√2 : ℝ) • w).re, ((√2 : ℝ) • w).im) = w := by
      unfold toC'
      apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_ofReal] <;>
        field_simp <;> rw [hs] <;> ring
    rw [ht, gaussianPDFReal_mul]
    congr 2
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.normSq_apply]
    rw [mul_pow, mul_pow, hs]; ring_nf
  simp_rw [e4] at e3
  have e5 : ∫ z : ℂ, π⁻¹ * Real.exp (-Complex.normSq z) * F z
      = 2 * ∫ w : ℂ, (2 * π)⁻¹ * Real.exp (-Complex.normSq w) * F w := by
    rw [← integral_const_mul]
    congr 1; funext w; field_simp
  rw [e5, e3, smul_eq_mul]
  norm_num; ring

theorem integral_gaussC_polar (F : ℂ → ℝ) (hF : Measurable F) :
    ∫ z, F z ∂gaussC = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      p.1 * (π⁻¹ * Real.exp (-p.1 ^ 2)) * F (Complex.polarCoord.symm p) := by
  have hT : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [integral_gaussC_eq_volume F hF, ← Complex.integral_comp_polarCoord_symm, hT]
  congr 1; funext p
  rw [smul_eq_mul, Complex.normSq_eq_norm_sq, Complex.norm_polarCoord_symm, sq_abs]
  ring

lemma norm_polarCoord_symm_of_mem {p : ℝ × ℝ} (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π) :
    ‖Complex.polarCoord.symm p‖ = p.1 := by
  rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]

lemma integral_gaussC_radial (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ z, f ‖z‖ ∂gaussC = 2 * ∫ r in Ioi (0 : ℝ), r * Real.exp (-r ^ 2) * f r := by
  rw [integral_gaussC_polar (fun z => f ‖z‖) (hf.comp measurable_norm)]
  have hp : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      p.1 * (π⁻¹ * Real.exp (-p.1 ^ 2)) * f ‖Complex.polarCoord.symm p‖
        = (π⁻¹ * (p.1 * Real.exp (-p.1 ^ 2) * f p.1)) * (1 : ℝ) := by
    intro p hp
    rw [norm_polarCoord_symm_of_mem hp]; ring
  have hprod := setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun r : ℝ => π⁻¹ * (r * Real.exp (-r ^ 2) * f r)) (fun _ : ℝ => (1 : ℝ))
    (Ioi 0) (Ioo (-π) π)
  beta_reduce at hprod
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hp,
    Measure.volume_eq_prod, hprod, integral_const_mul]
  have hangle : ∫ _θ in Ioo (-π) π, (1 : ℝ) = 2 * π := by
    simp only [integral_const, smul_eq_mul, mul_one, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Ioo]
    rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring
  rw [hangle]; field_simp

theorem integral_normSq_pow_eq (n : ℕ) :
    ∫ z : ℂ, Complex.normSq z ^ n ∂gaussC = n.factorial := by
  have heq : ∀ z : ℂ, Complex.normSq z ^ n = ‖z‖ ^ (2 * n) := fun z => by
    rw [Complex.normSq_eq_norm_sq, ← pow_mul]
  simp_rw [heq]
  rw [integral_gaussC_radial (fun r => r ^ (2 * n)) (by fun_prop),
    ← Real.Gamma_nat_eq_factorial n, Real.Gamma_eq_integral (by positivity)]
  conv_rhs => rw [← integral_comp_rpow_Ioi_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hp : (r ^ (2 : ℝ)) ^ ((n : ℝ) + 1 - 1) = r ^ (2 * n) := by
    rw [← rpow_mul hr.le, show (2 : ℝ) * ((n : ℝ) + 1 - 1) = ((2 * n : ℕ) : ℝ) by push_cast; ring]
    exact rpow_natCast _ _
  rw [hp]; norm_num [smul_eq_mul]; ring

theorem integral_norm_odd_pow (n : ℕ) :
    ∫ z : ℂ, ‖z‖ ^ (2 * n + 1) ∂gaussC = Real.Gamma ((n : ℝ) + 3 / 2) := by
  rw [integral_gaussC_radial (fun r => r ^ (2 * n + 1)) (by fun_prop),
    Real.Gamma_eq_integral (by positivity)]
  conv_rhs => rw [← integral_comp_rpow_Ioi_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hp : (r ^ (2 : ℝ)) ^ ((n : ℝ) + 3 / 2 - 1) = r ^ (2 * n + 1) := by
    rw [← rpow_mul hr.le,
      show (2 : ℝ) * ((n : ℝ) + 3 / 2 - 1) = ((2 * n + 1 : ℕ) : ℝ) by push_cast; ring]
    exact rpow_natCast _ _
  rw [hp]; norm_num [smul_eq_mul]; ring

end
end QuantumXY.Gaussian
end

section
-- QuantumXY.Tilt
/-! Conditional Gaussian translations and scaling. The exponential kernel
is relative to the product of two independent complex normals. -/
noncomputable section
namespace QuantumXY.Gaussian
open MeasureTheory Real

def cosine (x y : ℂ) : ℝ := inner ℝ x y / (‖x‖ * ‖y‖)

lemma cosine_meas : Measurable (fun p : ℂ × ℂ => cosine p.1 p.2) := by
  unfold cosine
  exact (continuous_fst.inner continuous_snd).measurable.div
    (measurable_fst.norm.mul measurable_snd.norm)

lemma cosine_le (x y : ℂ) : |cosine x y| ≤ 1 :=
  abs_real_inner_div_norm_mul_norm_le_one x y

lemma cosine_scale {s : ℝ} (hs : 0 < s) (x y : ℂ) :
    cosine (s • x) (s • y) = cosine x y := by
  unfold cosine
  rw [real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_eq_abs,abs_of_pos hs,show s*‖x‖*(s*‖y‖) = s^2*(‖x‖*‖y‖) by ring,
    ← mul_assoc,← sq,mul_div_mul_left _ _ (by positivity : s^2 ≠ 0)]

lemma translate (a : ℂ) (f : ℂ → ℝ) (hf : Measurable f) :
    (∫ y, f (a+y) ∂gaussC) =
      ∫ y, Real.exp (2*inner ℝ a y-‖a‖^2)*f y ∂gaussC := by
  rw [integral_gaussC_eq_volume (fun y => f (a+y)) (by fun_prop),
    integral_gaussC_eq_volume _ (by fun_prop)]
  rw [← integral_add_left_eq_self a (f := fun y : ℂ =>
    π⁻¹ * Real.exp (-Complex.normSq y) * (Real.exp (2*inner ℝ a y-‖a‖^2)*f y))]
  congr 1
  funext y
  conv_rhs => rw [← mul_assoc,mul_assoc (π⁻¹),← Real.exp_add]
  rw [Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, norm_add_sq_real,inner_add_right,real_inner_self_eq_norm_sq]
  ring_nf

lemma dilate {s : ℝ} (hs : 0 < s) (f : ℂ → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂gaussC) =
      s^2 * ∫ x, Real.exp ((1-s^2)*‖x‖^2)*f (s • x) ∂gaussC := by
  rw [integral_gaussC_eq_volume _ hf,integral_gaussC_eq_volume _ (by fun_prop)]
  have he := Measure.integral_comp_smul (μ := (volume : Measure ℂ))
    (fun z : ℂ => π⁻¹ * Real.exp (-Complex.normSq z) * f z) s
  rw [Complex.finrank_real_complex,abs_of_pos (by positivity),smul_eq_mul] at he
  rw [← mul_inv_cancel_left₀ (by positivity : s^2 ≠ 0)
    (∫ z : ℂ, π⁻¹ * Real.exp (-Complex.normSq z) * f z),← he]
  congr 2
  funext x
  conv_rhs => rw [← mul_assoc,mul_assoc (π⁻¹),← Real.exp_add]
  rw [Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  ring_nf

def kernel (t : ℝ) (p : ℂ × ℂ) := Real.exp (2*t*inner ℝ p.1 p.2)

lemma kernel_meas (t : ℝ) : Measurable (kernel t) := by unfold kernel; fun_prop

lemma conditional (t : ℝ) (x : ℂ) (g : ℂ → ℝ) (hg : Measurable g) :
    (∫ y, kernel t (x,y) * g y ∂gaussC) =
      Real.exp (t^2*‖x‖^2) * ∫ y, g (t • x + y) ∂gaussC := by
  rw [translate _ _ hg,← integral_const_mul]
  congr 1
  funext y
  simp only [kernel, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← mul_assoc,← Real.exp_add]
  ring_nf

lemma integrable_exp {a : ℝ} (ha : a < 1) :
    Integrable (fun x : ℂ => Real.exp (a*‖x‖^2)) gaussC := by
  have he := dilate (Real.sqrt_pos.mpr (sub_pos.mpr ha)) (fun _ => 1) measurable_const
  rw [Real.sq_sqrt (by linarith),sub_sub_cancel] at he
  simp only [mul_one,integral_const,probReal_univ,one_smul] at he
  apply Integrable.of_integral_ne_zero
  intro h
  rw [h,mul_zero] at he
  exact one_ne_zero he

lemma integrable_kernel {t : ℝ} (ht : |t| < 1) : Integrable (kernel t) mu2 := by
  have hi := integrable_exp ht
  refine (hi.mul_prod hi).mono' (kernel_meas t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ⟨x,y⟩ => ?_)
  simp only [kernel, Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) (abs_nonneg t)
  rw [← abs_mul] at h
  nlinarith only [le_abs_self (t * inner ℝ x y),h,
    mul_nonneg (abs_nonneg t) (sq_nonneg (‖x‖-‖y‖))]

end QuantumXY.Gaussian
end
end

section
-- QuantumXY.Radial
/-! Separating radius and direction in an independent pair of projections. -/
noncomputable section
namespace QuantumXY.Gaussian
open Real MeasureTheory Set
open scoped ComplexConjugate

lemma nonzero : ∀ᵐ x ∂gaussC, x ≠ 0 := by
  have he : gaussC.real {0} = 0 := by
    rw [← integral_indicator_one (measurableSet_singleton (0 : ℂ)),
      integral_gaussC_eq_volume (Set.indicator ({0} : Set ℂ) 1) (measurable_one.indicator (measurableSet_singleton _))]
    apply integral_eq_zero_of_ae
    filter_upwards [volume.ae_ne (0 : ℂ)] with x hx
    simp [hx]
  have hz : gaussC {0} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp he
  simpa [ae_iff] using hz

def radius (n : ℕ) := ∫ x : ℂ, ‖x‖^n ∂gaussC

lemma radius_even (k : ℕ) : radius (2*k) = k.factorial := by
  unfold radius
  simp_rw [pow_mul,← Complex.normSq_eq_norm_sq]
  exact integral_normSq_pow_eq k

lemma radius_odd (k : ℕ) : radius (2*k+1) = Real.Gamma ((k:ℝ)+3/2) :=
  integral_norm_odd_pow k

lemma radius_pos (n : ℕ) : 0 < radius n := by
  rcases Nat.even_or_odd n with ⟨k,h⟩ | ⟨k,h⟩
  · rw [h,← two_mul,radius_even]
    positivity
  rw [h,radius_odd]
  exact Real.Gamma_pos_of_pos (by positivity)

lemma radius_integrable (n : ℕ) : Integrable (fun z : ℂ => ‖z‖^n) gaussC :=
  Integrable.of_integral_ne_zero (radius_pos n).ne'

lemma polar_cos (p : ℝ × ℝ) (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π) :
    cosine 1 (Complex.polarCoord.symm p) = Real.cos p.2 := by
  have h : 0 < p.1 := hp.1
  rw [cosine,norm_one,one_mul,norm_polarCoord_symm_of_mem hp,Complex.inner,
    Complex.polarCoord_symm_apply]
  simp [ne_of_gt h,-Complex.ofReal_cos]

lemma radial_angle (n k : ℕ) :
    (∫ y : ℂ, ‖y‖^n * |cosine 1 y|^k ∂gaussC) = radius n * circle k := by
  have hf : Measurable (fun y : ℂ => ‖y‖^n * |cosine 1 y|^k) :=
    (measurable_norm.pow_const _).mul
      ((continuous_abs.measurable.comp (cosine_meas.comp (measurable_const.prodMk measurable_id))).pow_const _)
  rw [integral_gaussC_polar _ hf]
  have hp : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      p.1 * (π⁻¹ * Real.exp (-p.1 ^ 2)) *
        (‖Complex.polarCoord.symm p‖^n * |cosine 1 (Complex.polarCoord.symm p)|^k) =
        (π⁻¹ * (p.1 * Real.exp (-p.1 ^ 2) * p.1^n)) * |Real.cos p.2|^k := by
    intro p h
    rw [norm_polarCoord_symm_of_mem h,polar_cos p h]
    ring
  have he := setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun r : ℝ => π⁻¹ * (r * Real.exp (-r ^ 2) * r^n)) (fun θ : ℝ => |Real.cos θ|^k)
    (Ioi 0) (Ioo (-π) π)
  beta_reduce at he
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hp,
    Measure.volume_eq_prod,he,integral_const_mul,circle_eq,radius,
    integral_gaussC_radial (fun r => r ^ n) (by fun_prop)]
  field_simp

lemma rotate_cos {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    cosine x ((‖x‖⁻¹ • x) * y) = cosine 1 y := by
  have hn := norm_pos_iff.mpr hx
  have hc : ‖‖x‖⁻¹ • x‖ = 1 := by simp [hx]
  rw [cosine,cosine,norm_mul,hc,norm_one,one_mul,Complex.inner,Complex.inner]
  have he : (‖x‖⁻¹ • x) * y * conj x = ‖x‖ • y := by
    rw [smul_mul_assoc,smul_mul_assoc,mul_right_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp only [Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_inv]
    field_simp
  rw [he]
  simp only [Complex.smul_re,smul_eq_mul,map_one,mul_one]
  rw [mul_div_mul_left _ _ hn.ne']

lemma radial_pair (n k : ℕ) :
    (∫ p, (‖p.1‖^n * ‖p.2‖^n) * |cosine p.1 p.2|^k ∂mu2) =
      radius n ^ 2 * circle k := by
  have hi : Integrable (fun p : ℂ × ℂ => (‖p.1‖^n * ‖p.2‖^n) * |cosine p.1 p.2|^k) mu2 := by
    refine ((radius_integrable n).mul_prod (radius_integrable n)).mono'
      (Measurable.aestronglyMeasurable (((measurable_fst.norm.pow_const n).mul (measurable_snd.norm.pow_const n)).mul
        ((continuous_abs.measurable.comp cosine_meas).pow_const k))) (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (abs_nonneg _) (cosine_le _ _))
  rw [integral_prod _ hi, sq,mul_assoc]
  conv_rhs => lhs; unfold radius
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [nonzero] with x hx
  have hc : ‖‖x‖⁻¹ • x‖ = 1 := by simp [hx]
  rw [← integral_rot_gaussC _ hc (fun y => (‖x‖^n*‖y‖^n) * |cosine x y|^k)]
  simp only [norm_mul,hc,one_mul,rotate_cos hx,mul_assoc]
  rw [integral_const_mul,radial_angle]

end QuantumXY.Gaussian
end
end

section
-- QuantumXY.Expansion
/-! Scale a correlated pair to the exponential tilt of two independent
normals, then exchange integration with the exponential series. -/
noncomputable section
namespace QuantumXY.Gaussian
open MeasureTheory Real

def sample (t : ℝ) (p : ℂ × ℂ) : ℝ :=
  cosine p.1 (t • p.1 + (√(1-t^2)) • p.2)

lemma sample_meas (t : ℝ) : Measurable (sample t) :=
  by
    have hm : Continuous (fun p : ℂ × ℂ => (p.1,t • p.1 + (√(1-t^2)) • p.2)) := by fun_prop
    unfold sample
    simpa only [Function.comp_def] using! cosine_meas.comp hm.measurable

lemma sample_le (t : ℝ) (p : ℂ × ℂ) : |sample t p| ≤ 1 := cosine_le _ _

variable {t : ℝ} {f : ℝ → ℝ}

lemma sq_lt (ht : |t| < 1) : t^2 < 1 := by
  obtain ⟨hl,hu⟩ := abs_lt.mp ht
  nlinarith

lemma bounded_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Measurable g)
    (hb : ∀ p, |g p| ≤ 1) : Integrable g μ :=
  (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb p)

set_option maxHeartbeats 650000 in
lemma tilt (ht : |t| < 1) (hf : Measurable f) (hb : ∀ r, |r| ≤ 1 → |f r| ≤ 1) :
    (∫ p, f (sample t p) ∂mu2) =
      (1-t^2) * ∫ p, kernel t p * f (cosine p.1 p.2) ∂mu2 := by
  have hi : Integrable (fun p => f (sample t p)) mu2 := bounded_integral (μ := mu2) (hf.comp (sample_meas t))
    (fun p => hb _ (sample_le t p))
  have hk : Integrable (fun p => kernel t p * f (cosine p.1 p.2)) mu2 := by
    refine (integrable_kernel ht).mono'
      ((kernel_meas t).mul (hf.comp cosine_meas)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < kernel t p from Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (hb _ (cosine_le _ _))
  have hpos := Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt ht))
  have hm : Measurable (fun x => ∫ y, f (sample t (x,y)) ∂gaussC) :=
    (hf.comp (sample_meas t)).stronglyMeasurable.integral_prod_right'.measurable
  rw [integral_prod _ hi,integral_prod _ hk,dilate hpos _ hm,
    Real.sq_sqrt (sub_nonneg.mpr (sq_lt ht).le)]
  congr 2
  funext x
  rw [conditional t x (fun y => f (cosine x y))
    (hf.comp (cosine_meas.comp (measurable_const.prodMk measurable_id))),sub_sub_cancel]
  congr 2
  funext y
  unfold sample
  rw [smul_comm t,← smul_add,cosine_scale hpos]

lemma exp_power (u : ℝ) :
    HasSum (fun n : ℕ => u ^ n / n.factorial) (Real.exp u) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp u

def component (f : ℝ → ℝ) (n : ℕ) (p : ℂ × ℂ) :=
  inner ℝ p.1 p.2 ^ n * f (cosine p.1 p.2)

lemma component_meas (hf : Measurable f) (n : ℕ) : Measurable (component f n) :=
  ((continuous_fst.inner continuous_snd).pow n).measurable.mul (hf.comp cosine_meas)

lemma expansion (ht : |t| < 1) (hf : Measurable f) (hb : ∀ r, |r| ≤ 1 → |f r| ≤ 1) :
    HasSum (fun n : ℕ => ((2*t)^n / n.factorial) * ∫ p, component f n p ∂mu2)
      (∫ p, kernel t p * f (cosine p.1 p.2) ∂mu2) := by
  let u := fun p : ℂ × ℂ => 2*t*inner ℝ p.1 p.2
  have he : Integrable (fun p => Real.exp |u p|) mu2 := by
    have hu : Measurable u := by unfold u; fun_prop
    refine ((integrable_kernel ht).add (integrable_kernel (t := -t) (by rwa [abs_neg]))).mono'
      (continuous_abs.measurable.comp hu).exp.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply,Real.norm_of_nonneg (Real.exp_pos _).le,kernel,mul_neg,neg_mul]
    rcases le_total 0 (u p) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos h]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  simp_rw [← integral_const_mul]
  apply hasSum_integral_of_dominated_convergence (fun n p => |u p| ^ n / n.factorial)
  · exact fun n => (measurable_const.mul (component_meas hf n)).aestronglyMeasurable
  · intro n
    refine Filter.Eventually.of_forall fun p => ?_
    unfold component
    rw [← mul_assoc,Real.norm_eq_abs,abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (hb _ (cosine_le _ _))).trans_eq ?_
    unfold u
    rw [div_mul_eq_mul_div,← mul_pow,abs_div,abs_pow,abs_of_nonneg (by positivity :
      0 ≤ (n.factorial:ℝ))]
  · exact Filter.Eventually.of_forall fun p => (exp_power |u p|).summable
  · simp_rw [(exp_power _).tsum_eq]
    exact he
  · refine Filter.Eventually.of_forall fun p => ?_
    simp only [component,← mul_assoc,div_mul_eq_mul_div,← mul_pow]
    simpa only [div_mul_eq_mul_div,kernel,u] using! (exp_power (u p)).mul_right (f (cosine p.1 p.2))

end QuantumXY.Gaussian
end
end

section
-- QuantumXY.Parity
/-! The two possible parities of the angular observable leave complementary
terms of the same exponential series. -/
noncomputable section
namespace QuantumXY.Gaussian
open MeasureTheory

private lemma vanish (f : ℝ → ℝ) (n : ℕ)
    (h : ∀ x y, component f n (x,-y) = -component f n (x,y)) :
    (∫ p, component f n p ∂mu2) = 0 := by
  by_cases hi : Integrable (component f n) mu2
  · rw [integral_prod _ hi]
    have he (x : ℂ) : (∫ y, component f n (x,y) ∂gaussC) = 0 := by
      have ht := integral_rot_gaussC (-1) (by simp) (fun y => component f n (x,y))
      simp only [neg_one_mul,h,integral_neg] at ht
      linarith
    simp_rw [he,integral_zero]
  exact integral_undef hi

lemma signed_even (k : ℕ) : (∫ p, component id (2*k) p ∂mu2) = 0 := by
  apply vanish
  intro x y
  simp only [component,id_eq,cosine,inner_neg_right,norm_neg,pow_mul,neg_sq,neg_div,mul_neg]

lemma absolute_odd (k : ℕ) : (∫ p, component abs (2*k+1) p ∂mu2) = 0 := by
  apply vanish
  intro x y
  simp only [component,cosine,inner_neg_right,norm_neg,pow_succ _ (2*k),pow_mul,neg_sq,
    neg_div,abs_neg,mul_neg,neg_mul]

lemma factor (x y : ℂ) : inner ℝ x y = ‖x‖ * ‖y‖ * cosine x y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [cosine,mul_div_cancel₀ _ (by simp [hx,hy])]

lemma signed_odd (k : ℕ) : (∫ p, component id (2*k+1) p ∂mu2) =
    radius (2*k+1)^2 * circle (2*k+2) := by
  rw [← radial_pair]
  congr 1
  funext p
  rw [component,id_eq,factor,mul_pow,mul_pow,mul_assoc _ (cosine _ _ ^ _),← pow_succ]
  rw [show 2*k+1+1 = 2*k+2 by omega,show 2*k+2 = 2*(k+1) by omega]
  simp only [pow_mul,sq_abs]

lemma absolute_even (k : ℕ) : (∫ p, component abs (2*k) p ∂mu2) =
    radius (2*k)^2 * circle (2*k+1) := by
  rw [← radial_pair]
  congr 1
  funext p
  rw [component,factor,mul_pow,mul_pow,pow_succ]
  simp only [pow_mul,sq_abs,mul_assoc]

end QuantumXY.Gaussian
end
end

section
-- QuantumXY.TentIntegral
/-! Pairing opposite Gaussian samples removes the angular bias from a
lower bound on the positive part of each profile increment. -/
noncomputable section
namespace QuantumXY.Gaussian
open Real MeasureTheory Set

private lemma paired_circle (L : ℝ) :
    (∫ θ in Ioo (-π) π, paired L (cos θ)) = 4 * ∫ θ in (0:ℝ)..π/2, paired L (cos θ) := by
  let f := fun θ : ℝ => paired L (cos θ)
  have hc : Continuous f := (paired_cont L).comp continuous_cos
  have hi := hc.intervalIntegrable (μ := volume)
  have he : (∫ θ in (-π)..0, f θ) = ∫ θ in (0 : ℝ)..π, f θ := by
    simpa [f] using (intervalIntegral.integral_comp_neg (a := 0) (b := π) f).symm
  have hr : (∫ θ in π/2..π, f θ) = ∫ θ in (0 : ℝ)..π/2, f θ := by
    simpa only [f,Real.cos_pi_sub,paired_neg,sub_zero,show π-π/2 = π/2 by ring] using
      (intervalIntegral.integral_comp_sub_left (a := 0) (b := π/2) f π).symm
  change (∫ θ in Ioo (-π) π, f θ) = 4 * ∫ θ in (0:ℝ)..π/2, f θ
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] :
    -π ≤ π),← intervalIntegral.integral_add_adjacent_intervals (hi (-π) 0) (hi 0 π),he,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (π/2)) (hi (π/2) π),hr]
  ring

set_option maxHeartbeats 650000 in
private lemma paired_radial (L : ℝ) :
    (∫ y : ℂ, paired L (cosine 1 y) ∂gaussC) =
      2/π * ∫ θ in (0:ℝ)..π/2, paired L (cos θ) := by
  have hf : Measurable (fun y : ℂ => paired L (cosine 1 y)) :=
    (paired_cont L).measurable.comp (cosine_meas.comp (measurable_const.prodMk measurable_id))
  rw [integral_gaussC_polar _ hf]
  have hp : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      p.1 * (π⁻¹ * Real.exp (-p.1 ^ 2)) * paired L (cosine 1 (Complex.polarCoord.symm p)) =
        (π⁻¹ * (p.1 * Real.exp (-p.1 ^ 2) * 1)) * paired L (Real.cos p.2) := by
    intro p h
    rw [polar_cos p h]
    ring
  have he := setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun r : ℝ => π⁻¹ * (r * Real.exp (-r ^ 2) * 1)) (fun θ : ℝ => paired L (cos θ))
    (Ioi 0) (Ioo (-π) π)
  beta_reduce at he
  have hn := integral_gaussC_radial (fun _ => 1) measurable_const
  rw [integral_const,probReal_univ,one_smul] at hn
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hp,
    Measure.volume_eq_prod,he,integral_const_mul,paired_circle]
  rw [show (∫ r in Ioi (0:ℝ), r*exp (-r^2)*1) = 1/2 by linarith only [hn]]
  ring

private lemma independent_pair {L : ℝ} (hl : 0 < L) (hu : L ≤ 3/5) :
    L*(1 + 2189/8000*L)/π ≤ ∫ p, paired L (cosine p.1 p.2) ∂mu2 := by
  have hi : Integrable (fun p : ℂ × ℂ => paired L (cosine p.1 p.2)) mu2 :=
    bounded_integral ((paired_cont L).measurable.comp cosine_meas) fun p => by
      rw [abs_of_nonneg (show 0 ≤ paired L _ from Real.sqrt_nonneg _)]
      exact paired_le hl (by linarith) _
  rw [integral_prod _ hi]
  have hh : (fun x : ℂ => ∫ y, paired L (cosine x y) ∂gaussC) =ᵐ[gaussC]
      (fun _ => 2/π * ∫ θ in (0:ℝ)..π/2, paired L (cos θ)) := by
    filter_upwards [nonzero] with x hx
    have hc : ‖‖x‖⁻¹ • x‖ = 1 := by simp [hx]
    rw [← integral_rot_gaussC _ hc (fun y => paired L (cosine x y))]
    simp only [rotate_cos hx,paired_radial]
  rw [integral_congr_ae hh,integral_const,probReal_univ,one_smul]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (paired_int hl hu)
    (by positivity : 0 ≤ 2/π))

private lemma paired_kernel (t L : ℝ) (p : ℂ × ℂ) :
    2 * paired L (cosine p.1 p.2) ≤ kernel t p * wedge L (cosine p.1 p.2) +
      kernel (-t) p * wedge L (cosine p.1 (-p.2)) := by
  have he : cosine p.1 (-p.2) = -cosine p.1 p.2 := by
    rw [cosine,inner_neg_right,norm_neg,neg_div,cosine]
  rw [he]
  have ha : 0 ≤ kernel t p * wedge L (cosine p.1 p.2) :=
    mul_nonneg (Real.exp_pos _).le (wedge_nonneg _ _)
  have hb : 0 ≤ kernel (-t) p * wedge L (-cosine p.1 p.2) :=
    mul_nonneg (Real.exp_pos _).le (wedge_nonneg _ _)
  have hi : kernel t p * kernel (-t) p = 1 := by
    rw [kernel,kernel,← exp_add,show 2*t*inner ℝ p.1 p.2 + 2*(-t)*inner ℝ p.1 p.2 = 0 by ring,
      exp_zero]
  have hm := Real.sq_sqrt (mul_nonneg (wedge_nonneg L (cosine p.1 p.2))
    (wedge_nonneg L (-cosine p.1 p.2)))
  unfold paired
  apply le_of_sq_le_sq _ (add_nonneg ha hb)
  have hg := congrArg (fun x => x * wedge L (cosine p.1 p.2) * wedge L (-cosine p.1 p.2)) hi
  linarith only [hm, hg, sq_nonneg (kernel t p * wedge L (cosine p.1 p.2) -
    kernel (-t) p * wedge L (-cosine p.1 p.2))]

lemma wedge_integrable {L : ℝ} (hl : 0 < L) (hu : L ≤ 3/5) (t : ℝ) :
    Integrable (fun p => wedge L (sample t p)) mu2 :=
  bounded_integral ((wedge_cont L).measurable.comp (sample_meas t)) fun p => by
    rw [abs_of_nonneg (wedge_nonneg _ _)]
    exact wedge_le hl (by linarith) _

private lemma opposite_kernel (t L : ℝ) (x : ℂ) :
    (∫ y, kernel (-t) (x,y) * wedge L (cosine x (-y)) ∂gaussC) =
      ∫ y, kernel t (x,y) * wedge L (cosine x y) ∂gaussC := by
  rw [← integral_rot_gaussC (-1) (by simp) (fun y => kernel t (x,y) * wedge L (cosine x y))]
  congr 1
  funext y
  rw [neg_one_mul,kernel,kernel,inner_neg_right,mul_neg,neg_mul,mul_neg]

private lemma kernel_wedge_integrable {s : ℝ} (L : ℝ) (hb : ∀ x, |wedge L x| ≤ 1)
    (hs : |s| < 1) (g : ℂ × ℂ → ℝ) (hg : Measurable g) :
    Integrable (fun p => kernel s p * wedge L (g p)) mu2 := by
  refine (integrable_kernel hs).mono'
    ((kernel_meas s).mul ((wedge_cont L).measurable.comp hg)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < kernel s p from Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (hb _)

set_option maxHeartbeats 650000 in
lemma wedge_lower {t L : ℝ} (ht : |t| ≤ 1) (hl : 0 < L) (hu : L ≤ 3/5) :
    (1-t^2) * (L*(1 + 2189/8000*L)/π) ≤ ∫ p, wedge L (sample t p) ∂mu2 := by
  rcases ht.eq_or_lt with h | h
  · rw [← sq_abs,h,one_pow,sub_self,zero_mul]
    exact integral_nonneg fun _ => wedge_nonneg _ _
  have hb (x : ℝ) : |wedge L x| ≤ 1 := by
    rw [abs_of_nonneg (wedge_nonneg _ _)]
    exact wedge_le hl (by linarith) _
  rw [tilt h (wedge_cont L).measurable (fun x _ => hb x)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (sq_lt h).le)
  refine (independent_pair hl hu).trans ?_
  have hi : Integrable (fun p : ℂ × ℂ => paired L (cosine p.1 p.2)) mu2 :=
    bounded_integral ((paired_cont L).measurable.comp cosine_meas) fun p => by
      rw [abs_of_nonneg (show 0 ≤ paired L _ from Real.sqrt_nonneg _)]
      exact paired_le hl (by linarith) _
  have hp := kernel_wedge_integrable L hb h _ cosine_meas
  have hg : Measurable (fun p : ℂ × ℂ => cosine p.1 (-p.2)) := by
    unfold cosine
    fun_prop
  have hm := kernel_wedge_integrable (s := -t) L hb (by rwa [abs_neg]) _ hg
  have he : (∫ p, kernel (-t) p * wedge L (cosine p.1 (-p.2)) ∂mu2) =
      ∫ p, kernel t p * wedge L (cosine p.1 p.2) ∂mu2 := by
    rw [integral_prod _ hm,integral_prod _ hp]
    congr 1
    funext x
    exact opposite_kernel t L x
  have hz := integral_mono (hi.const_mul 2) (hp.add hm) (paired_kernel t L)
  rw [integral_const_mul,integral_add' hp hm,he] at hz
  linarith only [hz]

end QuantumXY.Gaussian
end
end

section
-- QuantumXY.AngularCoefficients
/-! Evaluation of the angular coefficients. Multiplication by the
normalizing factor 1−t² takes the first difference of each sequence. -/
noncomputable section
namespace QuantumXY.Gaussian
open Real

def raw (n : ℕ) : ℝ := 2^n / n.factorial * (radius n ^2 * circle (n+1))

lemma raw_even (k : ℕ) : raw (2*k) = absCoeff k := by
  induction k with
  | zero => norm_num [raw,radius_even,show radius 0 = 1 by simpa using radius_even 0,
      circle_one,absCoeff]
  | succ k ih =>
    rw [absCoeff,← ih]
    unfold raw
    rw [radius_even,radius_even,Nat.factorial_succ,
      show 2*(k+1) = 2*k+2 by omega, show 2*k+2+1 = 2*k+1+2 by omega, circle_step,
      Nat.factorial_succ,Nat.factorial_succ, pow_add]
    push_cast
    field_simp
    ring

lemma raw_odd (k : ℕ) :
    raw (2*k+1) = π/4 * ((2*(k:ℝ)+1)^2 * coeff k) := by
  induction k with
  | zero =>
    have hg : Real.Gamma (3/2) = √π/2 := by
      rw [show (3:ℝ)/2 = 1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have hc : circle 2 = 1/2 := by simpa [circle_zero] using circle_step 0
    rw [raw,radius_odd]
    norm_num [coeff,hg,hc,div_pow,Real.sq_sqrt Real.pi_pos.le]
    ring
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega,coeff]
    have hr : radius (2*k+1+2) = ((k:ℝ)+3/2) * radius (2*k+1) := by
      rw [show 2*k+1+2 = 2*(k+1)+1 by omega,radius_odd,radius_odd,Nat.cast_succ,
        show (k:ℝ)+1+3/2 = k+3/2+1 by ring,Real.Gamma_add_one (by positivity)]
    calc
      raw (2*k+1+2) = raw (2*k+1) * ((2*(k:ℝ)+3)^2 / (4*(k+1)*(k+2))) := by
        unfold raw
        rw [hr,show 2*k+1+2+1 = 2*k+1+1+2 by omega,circle_step,Nat.factorial_succ,
          Nat.factorial_succ,pow_add]
        push_cast
        field_simp
        ring
      _ = _ := by rw [ih]; push_cast; ring

end QuantumXY.Gaussian
end
end

section
-- QuantumXY.PairIntegrals
/-! The two angular integrals computed on the open interval by the
exponential series and at the endpoints by collinearity. -/
noncomputable section
namespace QuantumXY.Gaussian
open MeasureTheory Real

private lemma split_series {g : ℕ → ℝ} {a : ℝ} (h : HasSum g a) :
    ∃ b d, HasSum (fun n => g (2*n)) b ∧ HasSum (fun n => g (2*n+1)) d ∧ a = b+d := by
  have he : Summable (fun n : ℕ => g (2*n)) :=
    h.summable.comp_injective (i := fun n => 2*n) (by intro i j hij; dsimp at hij; omega)
  have ho : Summable (fun n : ℕ => g (2*n+1)) :=
    h.summable.comp_injective (i := fun n => 2*n+1) (by intro i j hij; dsimp at hij; omega)
  exact ⟨_,_,he.hasSum,ho.hasSum,h.unique (he.hasSum.even_add_odd ho.hasSum)⟩

private lemma difference {g : ℕ → ℝ} {a : ℝ} (h : HasSum g a) (x : ℝ) :
    HasSum (fun n => g (n+1)-x*g n) ((1-x)*a - g 0) := by
  have hs := (hasSum_nat_add_iff' 1).2 h
  rw [Finset.sum_range_one] at hs
  rw [show (1-x)*a - g 0 = (a - g 0) - x*a by ring]
  exact hs.sub (h.mul_left x)

variable {t : ℝ}

private lemma signed_series (ht : |t| < 1) :
    HasSum (fun k : ℕ => raw (2*k+1)*t^(2*k+1))
      (∫ p, kernel t p * cosine p.1 p.2 ∂mu2) := by
  obtain ⟨b,d,he,ho,ha⟩ := split_series (expansion ht measurable_id (fun _ h => h))
  simp only [signed_even,mul_zero] at he
  have hb := he.unique (hasSum_zero (α := ℝ))
  rw [hb,zero_add] at ha
  change (∫ p, kernel t p * cosine p.1 p.2 ∂mu2) = d at ha
  rw [ha]
  convert ho using 1
  funext k
  rw [signed_odd,raw,mul_pow]
  ring

private lemma absolute_series (ht : |t| < 1) :
    HasSum (fun k : ℕ => raw (2*k)*t^(2*k))
      (∫ p, kernel t p * |cosine p.1 p.2| ∂mu2) := by
  obtain ⟨b,d,he,ho,ha⟩ := split_series
    (expansion ht (f := abs) continuous_abs.measurable (fun _ h => by rwa [abs_abs]))
  simp only [absolute_odd,mul_zero] at ho
  have hd := ho.unique (hasSum_zero (α := ℝ))
  rw [hd,add_zero] at ha
  rw [ha]
  convert he using 1
  funext k
  rw [absolute_even,raw,mul_pow]
  ring

theorem signed_interior (ht : |t| < 1) :
    (∫ p, sample t p ∂mu2) = signedMoment t := by
  have hs := difference (signed_series ht) (t^2)
  have ht' := abs_le.mp ht.le
  have hv := (hasSum_nat_add_iff' 1).2 (signed_phase.series t ht'.1 ht'.2)
  rw [Finset.sum_range_one] at hv
  have hd (k : ℕ) : raw (2*(k+1)+1)*t^(2*(k+1)+1) - t^2*(raw (2*k+1)*t^(2*k+1)) =
      π/4 * coeff (k+1) * t^(2*(k+1)+1) := by
    rw [raw_odd,raw_odd,coeff,show 2*(k+1)+1 = (2*k+1)+2 by omega,pow_add]
    push_cast
    field_simp
    ring
  simp_rw [hd] at hs
  have he := hs.unique hv
  rw [raw_odd 0] at he
  norm_num only [Nat.cast_zero, mul_zero, zero_add, one_pow, one_mul] at he
  have h := tilt ht measurable_id (fun _ h => h)
  simp only [id_eq] at h
  linarith only [he,h]

theorem absolute_interior (ht : |t| < 1) :
    (∫ p, |sample t p| ∂mu2) = absoluteMoment t := by
  have hs := difference (absolute_series ht) (t^2)
  have ht' := abs_le.mp ht.le
  have hv := absolute_phase t ht'.1 ht'.2
  have hd (k : ℕ) : raw (2*(k+1))*t^(2*(k+1)) - t^2*(raw (2*k)*t^(2*k)) =
      (absCoeff (k+1)-absCoeff k) * t^(2*(k+1)) := by
    rw [raw_even,raw_even,show 2*(k+1) = 2*k+2 by omega,pow_add]
    ring
  simp_rw [hd] at hs
  have he := hs.unique hv
  rw [raw_even,absCoeff, Nat.mul_zero,pow_zero,mul_one] at he
  rw [tilt ht (f := abs) continuous_abs.measurable (fun _ h => by rwa [abs_abs])]
  linarith only [he]

end QuantumXY.Gaussian
end
end

section
-- QuantumXY.Endpoints
/-! The boundary of the correlation interval. No use of an exponential
density at a singular covariance is necessary. -/
noncomputable section
namespace QuantumXY.Gaussian
open MeasureTheory

lemma first_nonzero : ∀ᵐ p ∂mu2, p.1 ≠ 0 :=
  Measure.quasiMeasurePreserving_fst.ae nonzero

variable {t : ℝ}

lemma boundary (ht : |t| = 1) : ∀ᵐ p ∂mu2, sample t p = t := by
  have hs : t^2 = 1 := by rw [← sq_abs,ht,one_pow]
  filter_upwards [first_nonzero] with p hp
  rw [sample,hs,sub_self,Real.sqrt_zero,zero_smul,add_zero,cosine,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,ht,one_mul,← sq,
    mul_div_cancel_right₀ _ (by positivity : ‖p.1‖^2 ≠ 0)]

lemma signed_boundary (ht : |t| = 1) : signedMoment t = t := by
  have hs : t^2 = 1 := by rw [← sq_abs,ht,one_pow]
  unfold signedMoment
  have he (k : ℕ) : t^(2*k+1) = t := by rw [pow_succ,pow_mul,hs,one_pow,one_mul]
  simp_rw [he]
  exact (signed_sum.mul_right t).tsum_eq.trans (one_mul _)

lemma absolute_boundary (ht : |t| = 1) : absoluteMoment t = 1 := by
  have hs : t^2 = 1 := by rw [← sq_abs,ht,one_pow]
  unfold absoluteMoment
  simp only [pow_mul,hs,one_pow,mul_one,abs_sum.tsum_eq]
  ring

theorem signed_eq (ht : |t| ≤ 1) :
    (∫ p, sample t p ∂mu2) = signedMoment t := by
  rcases ht.eq_or_lt with he | hl
  · rw [integral_congr_ae (g := fun _ => t) (boundary he),integral_const,
      probReal_univ,one_smul,signed_boundary he]
  exact signed_interior hl

theorem absolute_eq (ht : |t| ≤ 1) :
    (∫ p, |sample t p| ∂mu2) = absoluteMoment t := by
  rcases ht.eq_or_lt with he | hl
  · have hh : (fun p => |sample t p|) =ᵐ[mu2] (fun _ => |t|) :=
      (boundary he).mono fun _ h => congrArg abs h
    rw [integral_congr_ae hh,integral_const,probReal_univ,one_smul,he,absolute_boundary he]
  exact absolute_interior hl

end QuantumXY.Gaussian
end
end

section
-- QuantumXY.Projection
/-! A single complex Gaussian vector projects all real SDP vectors at once.
The two-coordinate law is proved by characteristic functions, including
the degenerate correlations at both endpoints. -/
noncomputable section
namespace QuantumXY.Gaussian
open MeasureTheory Real Finset

def source (V : Type*) [Fintype V] : Measure (V → ℂ) := Measure.pi fun _ => gaussC

instance (V : Type*) [Fintype V] : IsProbabilityMeasure (source V) := by
  unfold source
  infer_instance

variable {V : Type*} [Fintype V]

def project (u : EuclideanSpace ℝ V) : (V → ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g => ∑ i : V, u i • g i
      map_add' := fun g h => by simp only [Pi.add_apply,smul_add,sum_add_distrib]
      map_smul' := fun r g => by
        simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
        exact sum_congr rfl fun _ _ => smul_comm _ _ _ }

lemma project_neg (u : EuclideanSpace ℝ V) (x : V → ℂ) :
    project (-u) x = -project u x := by simp [project,sum_neg_distrib]

lemma project_single [DecidableEq V] (u : EuclideanSpace ℝ V) (i : V) (x : ℂ) :
    project u (Pi.single i x) = u i • x := by
  change (∑ j, u j • (Pi.single i x : V → ℂ) j) = _
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  simp

def correlate (t : ℝ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℂ ℂ)
    (t • ContinuousLinearMap.fst ℝ ℂ ℂ +
      √(1-t^2) • ContinuousLinearMap.snd ℝ ℂ ℂ)

lemma correlate_apply (t : ℝ) (p : ℂ × ℂ) :
    correlate t p = (p.1,t • p.1 + (√(1-t^2)) • p.2) := rfl

variable {a b : EuclideanSpace ℝ V} {t : ℝ}

lemma unit_sq (ha : ‖a‖ = 1) : ∑ i, (a i)^2 = 1 := by
  have hh := real_inner_self_eq_norm_sq a
  simpa only [PiLp.inner_apply,Real.inner_apply,← sq,ha,one_pow] using hh

lemma joint_sq (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = t)
    (u v : ℝ) : ∑ i, (a i*u+b i*v)^2 = (u+t*v)^2 + (√(1-t^2)*v)^2 := by
  have ht := abs_real_inner_le_norm a b
  rw [ha,hb,hab,one_mul] at ht
  have hs : t^2 ≤ 1 := by
    obtain ⟨hl,hu⟩ := abs_le.mp ht
    nlinarith
  have h : ∑ i, a i * b i = t := by simpa only [PiLp.inner_apply,Real.inner_apply] using hab
  have he (i : V) : (a i*u+b i*v)^2 = (a i)^2*u^2+(b i)^2*v^2+a i*b i*(2*u*v) := by ring
  simp_rw [he,sum_add_distrib,← sum_mul,unit_sq ha,unit_sq hb,h]
  rw [mul_pow (√_),Real.sq_sqrt (sub_nonneg.mpr hs)]
  ring

set_option maxHeartbeats 600000 in
theorem pair_law (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = t) :
    (source V).map (fun g => (project a g,project b g)) = mu2.map (correlate t) := by
  classical
  let Φ := (project a).prod (project b)
  change (source V).map Φ = _
  apply Measure.ext_of_charFunDual
  ext L
  let A : StrongDual ℝ ℂ := L.comp (.inl ℝ ℂ ℂ)
  let B : StrongDual ℝ ℂ := L.comp (.inr ℝ ℂ ℂ)
  have hl (x y : ℂ) : L (x,y) = A x+B y := by
    conv_lhs => rw [show (x,y) = (x,0)+(0,y) by simp]
    rw [map_add]
    rfl
  rw [charFunDual_map,charFunDual_map,source,charFunDual_pi,show mu2 = gaussC.prod gaussC from rfl,
    charFunDual_prod,charFunDual_gaussC,charFunDual_gaussC,← Complex.exp_add]
  simp_rw [charFunDual_gaussC,← Complex.exp_sum]
  congr 1
  have he (i : V) (z : ℂ) : ((L.comp Φ).comp (.single ℝ (fun _ : V => ℂ) i)) z =
      a i * A z + b i * B z := by
    change L (project a (Pi.single i z),project b (Pi.single i z)) = _
    rw [hl,project_single,project_single,map_smul,map_smul]
    rfl
  have hx (z : ℂ) : ((L.comp (correlate t)).comp (.inl ℝ ℂ ℂ)) z = A z+t*B z := by
    change L (correlate t (z,0)) = _
    rw [correlate_apply,hl,smul_zero,add_zero,map_smul]
    rfl
  have hy (z : ℂ) : ((L.comp (correlate t)).comp (.inr ℝ ℂ ℂ)) z = √(1-t^2)*B z := by
    change L (correlate t (0,z)) = _
    rw [correlate_apply,hl,map_zero,zero_add,smul_zero,zero_add,map_smul]
    rfl
  simp_rw [he,hx,hy,← Finset.sum_div,Finset.sum_neg_distrib,← Complex.ofReal_sum,
    Finset.sum_add_distrib,joint_sq ha hb hab]
  push_cast
  ring

end QuantumXY.Gaussian
end
end

section
-- QuantumXY.Qubit
/-! The physical representation on complex amplitudes indexed by bit strings.
The real inner product on this space sums the real parts of the Hermitian
products at each computational basis vector. -/
noncomputable section
namespace QuantumXY.Qubit

variable {V : Type*} [DecidableEq V]

lemma twice (i : V) : Function.Involutive (toggle i) := by
  intro b
  funext j
  by_cases h : j = i <;> simp [toggle,h]

lemma commute (i j : V) (b : V → Bool) :
    toggle j (toggle i b) = toggle i (toggle j b) := by
  funext k
  unfold toggle
  split_ifs <;> rfl

lemma phase_flip (a : Bool) : phase (!a) = -phase a := by
  cases a <;> simp [phase]

lemma phase_sq (a : Bool) : phase a * phase a = -1 := by
  cases a <;> simp [phase,Complex.I_mul_I]

lemma phase_iso (a : Bool) (x y : ℂ) :
    inner ℝ (phase a*x) (phase a*y) = inner ℝ x y := by
  cases a <;> simp [phase, Complex.inner, Complex.mul_re, Complex.mul_im]

variable [Fintype V]

lemma X_apply (i : V) (x : State V) (b : V → Bool) :
    X i x b = x (toggle i b) := one_mul _
lemma Y_apply (i : V) (x : State V) (b : V → Bool) :
    Y i x b = phase (b i) * x (toggle i b) := rfl

lemma X_sq (i : V) (x : State V) : X i (X i x) = x := by
  apply PiLp.ext
  intro b
  rw [X_apply,X_apply,twice i b]

lemma Y_sq (i : V) (x : State V) : Y i (Y i x) = x := by
  apply PiLp.ext
  intro b
  rw [Y_apply,Y_apply,twice i b,show toggle i b i = !(b i) by simp [toggle],
    phase_flip,← mul_assoc,mul_neg,phase_sq,neg_neg,one_mul]

private lemma iso (i : V) (x y : State V) :
    (∑ b, inner ℝ (x (toggle i b)) (y (toggle i b))) = inner ℝ x y :=
  Equiv.sum_comp (Function.Involutive.toPerm (toggle i) (twice i))
    (fun b => inner ℝ (x b) (y b))

/-- The Pauli representation on a register of |V| qubits. -/
def operators (V : Type*) [Fintype V] [DecidableEq V] : Pauli V (State V) where
  X := X
  Y := Y
  adjX i a b := by
    have h : ∀ x y, inner ℝ (X i x) (X i y) = inner ℝ x y := by
      intro x y
      rw [PiLp.inner_apply]
      simp only [X_apply]
      exact iso i x y
    simpa only [X_sq] using h a (X i b)
  adjY i a b := by
    have h : ∀ x y, inner ℝ (Y i x) (Y i y) = inner ℝ x y := by
      intro x y
      rw [PiLp.inner_apply]
      simp only [Y_apply,phase_iso]
      exact iso i x y
    simpa only [Y_sq] using h a (Y i b)
  sqX := X_sq
  sqY := Y_sq
  anti i x := by
    apply PiLp.ext
    intro b
    simp only [Y_apply,X_apply,PiLp.neg_apply,show toggle i b i = !(b i) by simp [toggle],
      phase_flip,neg_mul,neg_neg]
  xx _ x := by
    apply PiLp.ext
    intro b
    simp only [X_apply, commute]
  yy := by
    intro i j hij x
    apply PiLp.ext
    intro b
    simp only [Y_apply,show toggle i b j = b j by simp [toggle,hij.symm],
      show toggle j b i = b i by simp [toggle,hij], commute i j]
    ring
  xy := by
    intro i j hij x
    apply PiLp.ext
    intro b
    simp only [Y_apply,X_apply,show toggle i b j = b j by simp [toggle,hij.symm],commute i j]

end QuantumXY.Qubit
end
end

section
-- QuantumXY.Packing
/-! Arc weights and the incidence relation for disjoint edges. -/
noncomputable section
namespace QuantumXY.Refined

variable {V : Type*} [Fintype V] (G : Graph V)

def weight (e : V × V) := G.μ e.1 * G.q e.1 e.2

lemma weight_nonneg (e : V × V) : 0 ≤ weight G e :=
  mul_nonneg (G.μ0 e.1) (G.q0 e.1 e.2)

lemma arc_sum (f : V → V → ℝ) :
    G.arc f = ∑ e : V × V, weight G e * f e.1 e.2 := by
  simp only [Graph.arc,mean,weight,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

end QuantumXY.Refined
end
end

section
-- QuantumXY.Matching
/-! Disjoint positive-weight edges and their normalized profit. Each edge
is stored once, in either orientation, and contributes twice its arc mass. -/
noncomputable section
namespace QuantumXY
open Refined
variable {V : Type*} [Fintype V] {G : Graph V}

structure Matching (G : Graph V) where
  edges : Finset (V × V)
  pos : ∀ a ∈ edges, 0 < weight G a
  disjoint : ∀ a ∈ edges, ∀ b ∈ edges, touch a b → a = b

namespace Matching

variable (b : Matching G)

def profit (f : V → V → ℝ) :=
  ∑ e ∈ b.edges, 2 * weight G e * f e.1 e.2

def mass := b.profit (fun _ _ => 1)

open Classical in
def dir (i j : V) : ℝ := if (i,j) ∈ b.edges then 1 else 0

def flag (i j : V) := b.dir i j + b.dir j i
def degree (i : V) := ∑ j, b.flag i j

lemma symm (i j : V) : b.flag i j = b.flag j i := add_comm _ _

lemma nonneg (i j : V) : 0 ≤ b.flag i j := by
  unfold flag dir
  split_ifs <;> norm_num

lemma incident (i j : V) (h : b.flag i j ≠ 0) : (i,j) ∈ b.edges ∨ (j,i) ∈ b.edges := by
  by_contra! hh
  exact h (by simp [flag,dir,hh.1,hh.2])

lemma capacity (loopless : ∀ i, G.q i i = 0) (i j : V) :
    b.flag i j = 0 ∨ b.flag i j = 1 := by
  by_cases h : (i,j) ∈ b.edges
  · have hn : (j,i) ∉ b.edges := by
      intro hk
      have hh := b.disjoint (i,j) h (j,i) hk (Or.inr (Or.inl rfl))
      have he : i = j := congrArg Prod.fst hh
      subst j
      have ht := b.pos (i,i) h
      simp [weight,loopless] at ht
    simp [flag,dir,h,hn]
  by_cases k : (j,i) ∈ b.edges <;> simp [flag,dir,h,k]

lemma unique {i j k : V} (hj : b.flag i j ≠ 0) (hk : b.flag i k ≠ 0) : j = k := by
  rcases b.incident i j hj with h | h <;> rcases b.incident i k hk with l | l
  · exact congrArg Prod.snd (b.disjoint _ h _ l (Or.inl rfl))
  · have hh := b.disjoint _ h _ l (Or.inr (Or.inr (Or.inl rfl)))
    simp only [Prod.mk.injEq] at hh
    exact hh.2.trans hh.1
  · have hh := b.disjoint _ h _ l (Or.inr (Or.inl rfl))
    simp only [Prod.mk.injEq] at hh
    exact hh.1.trans hh.2
  · exact congrArg Prod.fst (b.disjoint _ h _ l (Or.inr (Or.inr (Or.inr rfl))))

lemma degree_le (loopless : ∀ i, G.q i i = 0) (i : V) : b.degree i ≤ 1 := by
  classical
  by_cases h : ∃ j, b.flag i j ≠ 0
  · obtain ⟨j,hj⟩ := h
    unfold degree
    rw [Finset.sum_eq_single j]
    · exact ((b.capacity loopless i j).resolve_left hj).le
    · exact fun k _ hk => Classical.byContradiction fun hh => hk (b.unique hh hj)
    · simp
  simp only [not_exists,not_not] at h
  simp [degree,h]

lemma supported (i j : V) (h : G.q i j = 0) : b.flag i j = 0 := by
  by_contra hh
  rcases b.incident i j hh with hk | hk
  · have ht := b.pos (i,j) hk
    simp [weight,h] at ht
  · have ht := b.pos (j,i) hk
    simp [weight,G.balance j i,h] at ht

theorem profit_eq {f : V → V → ℝ} (hf : ∀ i j, f i j = f j i) :
    b.profit f = G.arc (fun i j => b.flag i j * f i j) := by
  classical
  let d := fun i j => b.dir i j * f i j
  have he : (fun i j => b.flag i j * f i j) = fun i j => d i j + d j i := by
    funext i j
    unfold flag d
    rw [hf j i,add_mul]
  rw [he,Graph.arc_add,G.swap d,← two_mul,arc_sum]
  have hs : ∑ e : V × V, weight G e * d e.1 e.2 =
      ∑ e ∈ b.edges, weight G e * d e.1 e.2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    rintro ⟨i,j⟩ _ hn
    simp [d,dir,hn]
  rw [hs,Finset.mul_sum]
  exact Finset.sum_congr rfl fun e he' => by
    simp [d,dir,he',mul_assoc]

theorem maximum (G : Graph V) (f : V → V → ℝ) :
    ∃ b : Matching G, ∀ a : Matching G, a.profit f ≤ b.profit f := by
  classical
  let s := Finset.univ.filter fun E : Finset (V × V) =>
    (∀ a ∈ E, 0 < weight G a) ∧ (∀ a ∈ E, ∀ d ∈ E, touch a d → a = d)
  have hn : s.Nonempty := ⟨∅,by simp [s]⟩
  let score := fun E : Finset (V × V) => ∑ e ∈ E, 2*weight G e*f e.1 e.2
  obtain ⟨E,hE,hmax⟩ := s.exists_max_image score hn
  obtain ⟨hp,hd⟩ := (Finset.mem_filter.mp hE).2
  exact ⟨⟨E,hp,hd⟩,fun a => hmax a.edges
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.pos,a.disjoint⟩)⟩

end Matching
end QuantumXY
end
end

section
-- QuantumXY.FixedPairs
/-! A rational menu of pair attenuations. Each edge maximizes its own
net score before matching and before sampling the planar directions. -/
namespace QuantumXY.Matching

section Selection
variable {A : Type*} [LinearOrder A] (f : Fin 270 → A)

def winners := Finset.univ.filter fun k ↦ f k = Finset.univ.sup' Finset.univ_nonempty f

lemma winners_nonempty : (winners f).Nonempty := by
  obtain ⟨k,hk,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact ⟨k,Finset.mem_filter.mpr ⟨hk,h.symm⟩⟩

/-- Among all maximizing indices use the least one. -/
def firstBest := (winners f).min' (winners_nonempty f)

lemma firstBest_eq : f (firstBest f) = Finset.univ.sup' Finset.univ_nonempty f :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (winners_nonempty f))).2

end Selection

noncomputable section

variable {V R : Type*} [Fintype V] [NormedAddCommGroup R] [InnerProductSpace ℝ R]
  {G : Graph V} (b : Matching G) (v : V → R)

section Scores
variable (G : Graph V) (x : V → R) (i j : V)

def offer (k : Fin 270) :=
  Refined.bid k (corr x i j) (G.q i j) (G.q j i) (G.localX x i) (G.localX x j)

def net :=
  Refined.score (corr x i j) (G.q i j) (G.q j i) (G.localX x i) (G.localX x j)

def chosen := firstBest (offer G x i j)
def pairLoss := Refined.lossK (chosen G x i j)
def pairBoost := Refined.boostK (chosen G x i j)

lemma offer_symm : offer G x i j = offer G x j i := by
  funext k
  unfold offer Refined.bid corr
  rw [real_inner_comm (x i),
    add_comm (Refined.charge (Refined.lossK k) (G.localX x i) / G.q i j)]

lemma net_symm : net G x i j = net G x j i := by
  change Finset.univ.sup' Finset.univ_nonempty (offer G x i j) =
    Finset.univ.sup' Finset.univ_nonempty (offer G x j i)
  rw [offer_symm G x i j]

lemma net_nonneg : 0 ≤ net G x i j := Refined.score_nonneg _ _ _ _ _

lemma chosen_symm : chosen G x i j = chosen G x j i := by
  unfold chosen
  rw [offer_symm G x i j]

lemma pairLoss_symm : pairLoss G x i j = pairLoss G x j i := by
  unfold pairLoss
  rw [chosen_symm G x i j]

lemma pairLoss_bounds : 0 ≤ pairLoss G x i j ∧ pairLoss G x i j ≤ Refined.δ :=
  Refined.lossK_bounds _

lemma pairBoost_bounds : 0 ≤ pairBoost G x i j ∧ pairBoost G x i j ≤ 1 :=
  Refined.boostK_bounds _

lemma net_eq : net G x i j =
    pairBoost G x i j * (Refined.Cert.curve (corr x i j) +
      7/10 * pairLoss G x i j * (1-(corr x i j)^2)) -
    (Refined.charge (pairLoss G x i j) (G.localX x i)/G.q i j +
      Refined.charge (pairLoss G x i j) (G.localX x j)/G.q j i -
      2*Refined.charge (pairLoss G x i j) (corr x i j)) :=
  (firstBest_eq (offer G x i j)).symm

end Scores

def localLoss (i : V) := ∑ k, b.flag i k * pairLoss G v i k
def outerLoss (i j : V) := b.localLoss v i - b.flag i j * pairLoss G v i j

lemma localLoss_eq (i j : V) (h : b.flag i j = 1) : b.localLoss v i = pairLoss G v i j := by
  classical
  unfold localLoss
  rw [Finset.sum_eq_single j]
  · simp [h]
  · intro k _ hk
    have hh : b.flag i k = 0 := by
      by_contra ht
      exact hk (b.unique ht (by simp [h]))
    rw [hh,zero_mul]
  · simp

lemma outerLoss_zero (i j : V) (h : b.flag i j = 1) : b.outerLoss v i j = 0 := by
  simp [outerLoss,b.localLoss_eq v i j h,h]

lemma outerLoss_bounds (loopless : ∀ i, G.q i i = 0) (i j : V) :
    0 ≤ b.outerLoss v i j ∧ b.outerLoss v i j ≤ Refined.δ := by
  have hn (k : V) : 0 ≤ b.flag i k * pairLoss G v i k :=
    mul_nonneg (b.nonneg i k) (pairLoss_bounds G v i k).1
  have hh : b.localLoss v i ≤ Refined.δ := calc
    _ ≤ ∑ k, b.flag i k * Refined.δ := Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (pairLoss_bounds G v i k).2 (b.nonneg i k)
    _ = b.degree i * Refined.δ := (Finset.sum_mul _ _ _).symm
    _ ≤ Refined.δ := mul_le_of_le_one_left (by norm_num [Refined.δ]) (b.degree_le loopless i)
  exact ⟨sub_nonneg.mpr (Finset.single_le_sum (fun k _ ↦ hn k) (Finset.mem_univ j)),
    (sub_le_self _ (hn j)).trans hh⟩

/-- On a selected edge add the internal gain. Between blocks multiply
the signed moment by the polarization retained at each endpoint. -/
def energy : ℝ := G.arc fun i j ↦
  1 + (1-b.outerLoss v i j)*(1-b.outerLoss v j i)*signedMoment (corr v i j) +
    b.flag i j * pairBoost G v i j * (absoluteMoment (corr v i j) +
        7/10 * pairLoss G v i j * (1-(corr v i j)^2))

/-- The product (δ-a)(δ-d) pays for unequal attenuation. The remaining
cross term is covered by the upper bound on the clipped surplus. -/
theorem signed_loss {F : ℝ → ℝ} (hf : Phase F) {t a d : ℝ}
    (ht : -1 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ Refined.δ)
    (hd : 0 ≤ d) (hd' : d ≤ Refined.δ) :
    min (F t) t - (1-a)*(1-d)*F t ≤ Refined.charge a t + Refined.charge d t +
      (1-Refined.θ)*Refined.excess F t := by
  have he := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hd'))
    (Refined.excess_nonneg hf ht ht')
  have hp := mul_nonneg (mul_nonneg ha hd)
    (show 0 ≤ Refined.δ*(Refined.α*(1+t)-1+(1-t)/2) - (1-Refined.δ)*Refined.excess F t by
      unfold Refined.excess Refined.α Refined.δ
      linarith only [ht, min_le_right (F t) t])
  have hs := mul_nonneg (sq_nonneg (a-d)) (sub_nonneg.mpr ht')
  have hδ : Refined.δ ≤ 1 := by norm_num [Refined.δ]
  have hc := mul_le_mul_of_nonneg_left (min_le_left (F t) t)
    (mul_nonneg (sub_nonneg.mpr (ha'.trans hδ)) (sub_nonneg.mpr (hd'.trans hδ)))
  unfold Refined.charge Refined.unitCost Refined.θ
  unfold Refined.excess Refined.δ at he hp ⊢
  linarith only [he, hp, hs, hc]

private def transfer (i j : V) :=
  b.flag i j * (Refined.charge (pairLoss G v i j) (G.localX v i)/G.q i j) -
    Refined.charge (b.localLoss v i) (corr v i j)

private lemma transfer_zero (loopless : ∀ i, G.q i i = 0) : G.arc (b.transfer v) = 0 := by
  have he : ∀ i, mean (G.q i) (b.transfer v i) = 0 := by
    intro i
    have hc (s : ℝ) : mean (G.q i) (fun j ↦ Refined.charge s (corr v i j)) =
        Refined.charge s (G.localX v i) := by
      have haff (x : ℝ) : Refined.charge s x =
          s*(Refined.α - 1 + s/4) + s*(Refined.α - s/4)*x := by
        unfold Refined.charge Refined.unitCost; ring
      simp only [haff, mean_add, mean_mul, mean_const (G.row i)]
      rfl
    unfold transfer
    rw [mean_sub, hc, sub_eq_zero]
    have hsum : mean (G.q i) (fun j ↦ b.flag i j *
        (Refined.charge (pairLoss G v i j) (G.localX v i)/G.q i j)) =
        ∑ j, b.flag i j * Refined.charge (pairLoss G v i j) (G.localX v i) := by
      unfold mean
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : G.q i j = 0
      · simp [b.supported i j h]
      field_simp
    rw [hsum]
    by_cases hex : ∃ j, b.flag i j ≠ 0
    · classical
      obtain ⟨j₀, hj₀⟩ := hex
      have hf : b.flag i j₀ = 1 := (b.capacity loopless i j₀).resolve_left hj₀
      rw [b.localLoss_eq v i j₀ hf, Finset.sum_eq_single j₀]
      · simp [hf]
      · intro k _ hk
        have hk0 : b.flag i k = 0 := by
          by_contra ht
          exact hk (b.unique ht hj₀)
        simp [hk0]
      · simp
    · have hall : ∀ j, b.flag i j = 0 := fun j ↦ by
        by_contra hj
        exact hex ⟨j, hj⟩
      simp [localLoss, hall, Refined.charge]
  unfold Graph.arc
  simp only [he, mean_const G.total]

private lemma single_edge (loopless : ∀ i, G.q i i = 0) (hv : ∀ i, ‖v i‖ = 1) (i j : V) :
    1+min (signedMoment (corr v i j)) (corr v i j)-(1-Refined.θ)*Refined.excess signedMoment (corr v i j) +
      b.flag i j * net G v i j + (b.transfer v i j+b.transfer v j i) ≤
    1 + (1-b.outerLoss v i j)*(1-b.outerLoss v j i)*signedMoment (corr v i j) +
      b.flag i j * pairBoost G v i j * (absoluteMoment (corr v i j) +
        7/10 * pairLoss G v i j * (1-(corr v i j)^2)) := by
  obtain ⟨hl,hu⟩ := corr_bounds hv i j
  have ht : corr v j i = corr v i j := by unfold corr; rw [real_inner_comm]
  by_cases h : b.flag i j = 0
  · have hj : b.flag j i = 0 := (b.symm j i).trans h
    obtain ⟨ha,ha'⟩ := b.outerLoss_bounds v loopless i j
    obtain ⟨hd,hd'⟩ := b.outerLoss_bounds v loopless j i
    have hs := signed_loss signed_phase hl hu ha ha' hd hd'
    have hoi : b.outerLoss v i j = b.localLoss v i := by simp [outerLoss, h]
    have hoj : b.outerLoss v j i = b.localLoss v j := by simp [outerLoss, hj]
    rw [hoi, hoj] at hs ⊢
    simp only [transfer, h, hj, zero_mul, zero_sub, ht]
    linarith only [hs]
  · have hf : b.flag i j = 1 := (b.capacity loopless i j).resolve_left h
    have hfj : b.flag j i = 1 := (b.symm j i).trans hf
    rw [b.outerLoss_zero v i j hf, b.outerLoss_zero v j i hfj]
    have hli := b.localLoss_eq v i j hf
    have hlj : b.localLoss v j = pairLoss G v i j :=
      (b.localLoss_eq v j i hfj).trans (pairLoss_symm G v j i)
    have hg := mul_le_mul_of_nonneg_left (Refined.curve_le hl hu)
      (pairBoost_bounds G v i j).1
    have he := mul_nonneg (show 0 ≤ 1-Refined.θ by norm_num [Refined.θ, Refined.δ])
      (Refined.excess_nonneg signed_phase hl hu)
    unfold transfer
    rw [hf, hfj, hli, hlj, pairLoss_symm G v j i, net_eq, ht]
    linarith only [hg, he, min_le_left (signedMoment (corr v i j)) (corr v i j)]

/-- Every matching pays its menu profit in addition to the planar baseline
and the guaranteed fraction of the signed Gaussian surplus. -/
theorem lower (loopless : ∀ i, G.q i i = 0) (hv : ∀ i, ‖v i‖ = 1) :
    Refined.α*(1+G.arc (corr v)) +
      Refined.θ*G.arc (fun i j ↦ Refined.excess signedMoment (corr v i j)) +
      b.profit (net G v) ≤ b.energy v := by
  have h := G.arc_mono (b.single_edge v loopless hv)
  rw [Graph.arc_add, Graph.arc_add, Graph.arc_sub, Graph.arc_mul _ _ (1-Refined.θ),
    Graph.arc_add _ (b.transfer v), G.swap (b.transfer v), b.transfer_zero v loopless] at h
  rw [b.profit_eq (net_symm G v)]
  have hp : G.arc (fun i j ↦ 1 + min (signedMoment (corr v i j)) (corr v i j)) =
      Refined.α*(1+G.arc (corr v)) +
      G.arc (fun i j ↦ Refined.excess signedMoment (corr v i j)) := by
    unfold Refined.excess
    rw [Graph.arc_sub, Graph.arc_mul, Graph.arc_add _ (fun _ _ ↦ 1) (corr v), Graph.arc_const]
    ring
  rw [hp] at h
  unfold energy
  linarith only [h]

end
end QuantumXY.Matching
end

section
-- QuantumXY.Blocks
/-! A planar product amplitude multiplied by one real factor per selected
pair. Squared factors integrate to one under independent uniform bits. -/
noncomputable section
namespace QuantumXY.Qubit
open Refined
variable {V : Type*} [DecidableEq V]

structure Shape (V : Type*) where
  low : V × V → ℝ
  high : V × V → ℝ
  unit : ∀ e, low e ^ 2 + high e ^ 2 = 2

def flip (i j : V) (b : V → Bool) := toggle j (toggle i b)

namespace Shape

variable (s : Shape V)

def fac (e : V × V) (x : V → Bool) : ℝ :=
  if x e.1 = x e.2 then s.low e else s.high e

def amp (E : Finset (V × V)) (x : V → Bool) : ℝ :=
  ∏ e ∈ E, s.fac e x

lemma unchanged {e : V × V} {i : V} (h : ¬hit i e) (x : V → Bool) :
    s.fac e (toggle i x) = s.fac e x := by
  unfold hit at h
  push Not at h
  simp [fac,toggle,h.1,h.2]

lemma average {e : V × V} (h : e.1 ≠ e.2) (x : V → Bool) :
    s.fac e x ^ 2 + s.fac e (toggle e.1 x) ^ 2 = 2 := by
  simp only [fac,toggle,if_neg h.symm]
  cases x e.1 <;> cases x e.2 <;> simpa [add_comm] using s.unit e

variable [Fintype V] {G : Graph V}

lemma reduce (m : Matching G) (loopless : ∀ i, G.q i i = 0)
    (E : Finset (V × V)) (sub : E ⊆ m.edges)
    (F : (V → Bool) → ℝ) (inv : ∀ e ∈ E, ∀ b, F (toggle e.1 b) = F b) :
    ∑ b, F b * s.amp E b ^ 2 = ∑ b, F b := by
  induction E using Finset.induction_on with
  | empty => simp [amp]
  | @insert e E hn ih =>
    have he := sub (Finset.mem_insert_self e E)
    have hE : E ⊆ m.edges := (Finset.subset_insert _ _).trans sub
    have hh : e.1 ≠ e.2 := by
      have hp := m.pos e he
      intro h
      simp [weight,h,loopless] at hp
    have ha : ∀ b, s.amp E (toggle e.1 b) = s.amp E b := by
      intro b
      refine Finset.prod_congr rfl fun f hf => s.unchanged ?_ b
      intro hf'
      have ht : touch e f := by unfold hit at hf'; unfold touch; tauto
      exact hn ((m.disjoint e he f (hE hf) ht).symm ▸ hf)
    let T := fun b => F b * s.amp (insert e E) b ^ 2
    have h : ∀ b, T b + T (toggle e.1 b) = 2 * (F b * s.amp E b ^ 2) := by
      intro b
      have hf : ∀ c, s.amp (insert e E) c = s.fac e c * s.amp E c :=
        fun _ => Finset.prod_insert hn
      unfold T
      rw [inv e (Finset.mem_insert_self e E),hf,hf,ha]
      linarith only [congrArg (fun z => z * (F b * s.amp E b ^ 2)) (s.average hh b)]
    have ht := Equiv.sum_comp (Function.Involutive.toPerm (toggle e.1) (twice e.1)) T
    change ∑ b, T (toggle e.1 b) = ∑ b, T b at ht
    have heq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun b _ => h b)
    rw [Finset.sum_add_distrib,ht,← Finset.mul_sum,
      ih hE (fun f hf => inv f (Finset.mem_insert_of_mem hf))] at heq
    change ∑ b, T b = _
    linarith only [heq]

lemma norm_amp (m : Matching G) (loopless : ∀ i, G.q i i = 0) :
    ∑ b, s.amp m.edges b ^ 2 = (Fintype.card (V → Bool) : ℝ) := by
  simpa using s.reduce m loopless m.edges (Finset.Subset.refl _)
    (fun _ => 1) (fun _ _ _ => rfl)

end Shape
end QuantumXY.Qubit
end
end

section
-- QuantumXY.FlipSum
/-! Flipping the two sites of an XY edge. For different bits an internal
pair contributes the square of its high coefficient. A block crossing the
edge contributes the product of its two coefficients. -/
noncomputable section
namespace QuantumXY.Qubit.Shape
open Refined
variable {V : Type*} [DecidableEq V] (s : Shape V)

open Classical in
def gain (i j : V) (e : V × V) : ℝ :=
  if hit i e ∧ hit j e then s.high e ^ 2
  else if touch (i,j) e then s.low e * s.high e else 1

private lemma one_hit {i j : V} {e : V × V} (he : e.1 ≠ e.2)
    (hi : hit i e) (hj : ¬hit j e) (x : V → Bool) :
    s.fac e x * s.fac e (flip i j x) = s.low e * s.high e := by
  unfold flip
  rw [s.unchanged hj]
  rcases hi with h | h
  · subst i
    simp only [fac,toggle,if_neg he.symm]
    cases x e.1 <;> cases x e.2 <;> simp [mul_comm]
  subst i
  simp only [fac,toggle,if_neg he]
  cases x e.1 <;> cases x e.2 <;> simp [mul_comm]

private lemma touched {i j : V} (hij : i ≠ j) {e : V × V} (he : e.1 ≠ e.2)
    (h : touch (i,j) e) {x : V → Bool} (hd : x i ≠ x j) :
    s.fac e x * s.fac e (flip i j x) = s.gain i j e := by
  unfold gain
  rw [if_pos h]
  split
  · rename_i ht
    have hab : e = (i,j) ∨ e = (j,i) := by
      obtain ⟨a,b⟩ := e
      simp only [hit,Prod.mk.injEq] at ht he ⊢
      grind
    rcases hab with rfl | rfl <;>
      simp [fac,flip,toggle,hij,hij.symm,hd,Ne.symm hd,sq]
  rename_i ht
  by_cases hi : hit i e
  · exact s.one_hit he hi (fun hj => ht ⟨hi,hj⟩) x
  have hj : hit j e := by unfold hit at hi ⊢; unfold touch at h; grind
  unfold flip
  rw [commute]
  exact s.one_hit he hj hi x

variable [Fintype V] {G : Graph V}

open Classical in
private lemma product (m : Matching G) (loopless : ∀ i, G.q i i = 0)
    {i j : V} (hij : i ≠ j) {x : V → Bool} (hd : x i ≠ x j) :
    s.amp m.edges x * s.amp m.edges (flip i j x) =
    (∏ e ∈ m.edges, s.gain i j e) *
      s.amp (m.edges.filter fun e => ¬touch (i,j) e) x ^ 2 := by
  unfold amp
  rw [← Finset.prod_mul_distrib,Finset.prod_filter,← Finset.prod_pow,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e he => ?_
  have hn : e.1 ≠ e.2 := by
    have hh := m.pos e he
    intro h
    simp [weight,h,loopless] at hh
  by_cases h : touch (i,j) e
  · rw [s.touched hij hn h hd,if_neg (not_not.mpr h),one_pow,mul_one]
  have hi : ¬hit i e := by unfold hit; unfold touch at h; grind
  have hj : ¬hit j e := by unfold hit; unfold touch at h; grind
  rw [gain,if_neg (fun k => hi k.1),if_neg h,if_pos h,one_mul,
    flip,s.unchanged hj,s.unchanged hi,sq]

def diff (i j : V) (x : V → Bool) : ℝ := if x i = x j then 0 else 2

lemma count {i j : V} (hij : i ≠ j) :
    ∑ x, diff i j x = (Fintype.card (V → Bool) : ℝ) := by
  have hh : ∀ x, diff i j x + diff i j (toggle i x) = 2 := by
    intro x
    simp only [diff,toggle,if_neg hij.symm]
    cases x i <;> cases x j <;> norm_num
  have he := Equiv.sum_comp (Function.Involutive.toPerm (toggle i) (twice i)) (diff i j)
  change ∑ x, diff i j (toggle i x) = ∑ x, diff i j x at he
  have ht : (∑ x, (diff i j x + diff i j (toggle i x))) = ∑ _ : V → Bool, (2:ℝ) :=
    Finset.sum_congr rfl fun x _ => hh x
  rw [Finset.sum_add_distrib,he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  linarith

theorem flip_sum (m : Matching G) (loopless : ∀ i, G.q i i = 0) {i j : V} (hij : i ≠ j) :
    ∑ x, diff i j x * (s.amp m.edges x * s.amp m.edges (flip i j x)) =
    (Fintype.card (V → Bool) : ℝ) * ∏ e ∈ m.edges, s.gain i j e := by
  classical
  let E := m.edges.filter fun e => ¬touch (i,j) e
  have h := s.reduce m loopless E (Finset.filter_subset _ _) (diff i j) (by
    intro e he x
    have hh := (Finset.mem_filter.mp he).2
    have hi : i ≠ e.1 := fun k => hh (Or.inl k.symm)
    have hj : j ≠ e.1 := fun k => hh (Or.inr (Or.inl k.symm))
    simp [diff,toggle,hi,hj])
  rw [count hij] at h
  rw [← h,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases he : x i = x j
  · simp [diff,he]
  rw [s.product m loopless hij he]
  unfold E
  ring

end QuantumXY.Qubit.Shape
end
end

section
-- QuantumXY.Amplitude
/-! Exact amplitudes of the output blocks in the computational basis.
The common normalization is the square root of the number of bit strings. -/
noncomputable section
namespace QuantumXY.Qubit
open scoped ComplexConjugate
variable {V : Type*} [DecidableEq V] [Fintype V]

def azimuth (z : V → ℂ) (b : V → Bool) : ℂ :=
  ∏ i, if b i then z i else 1

def cosine (z : V → ℂ) (i j : V) := -inner ℝ (z i) (z j)

variable {z : V → ℂ}

omit [DecidableEq V] in
lemma azimuth_unit (hz : ∀ i, ‖z i‖ = 1) (b : V → Bool) :
    ‖azimuth z b‖ = 1 := by
  unfold azimuth
  rw [norm_prod]
  exact Finset.prod_eq_one fun i _ => by split <;> simp [hz]

private lemma shift (hz : ∀ i, ‖z i‖ = 1) (i : V) (b : V → Bool) :
    azimuth z (toggle i b) = (if b i then conj (z i) else z i) * azimuth z b := by
  let f := fun (x : V → Bool) k => if x k then z k else 1
  have he : ∏ k ∈ Finset.univ.erase i, f (toggle i b) k =
      ∏ k ∈ Finset.univ.erase i, f b k := by
    refine Finset.prod_congr rfl fun k hk => ?_
    simp [f,toggle,(Finset.mem_erase.mp hk).1]
  have hi := Finset.mem_univ i
  change (∏ k, f (toggle i b) k) = _ * (∏ k, f b k)
  rw [← Finset.prod_erase_mul _ (f (toggle i b)) hi,← Finset.prod_erase_mul _ (f b) hi,he]
  have hc : conj (z i)*z i = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hz]
    norm_num
  have hh : f (toggle i b) i = (if b i then conj (z i) else z i)*f b i := by
    cases h : b i <;> simp [f,toggle,h,hc]
  rw [hh]
  ring

private lemma direction (hz : ∀ i, ‖z i‖ = 1) {i j : V} (hij : i ≠ j)
    {b : V → Bool} (hd : b i ≠ b j) :
    inner ℝ (azimuth z b) (azimuth z (flip i j b)) = -cosine z i j := by
  have he : azimuth z b * conj (azimuth z b) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,azimuth_unit hz]
    norm_num
  rw [Complex.inner,flip,shift hz,shift hz,show toggle i b j = b j by simp [toggle,hij.symm],
    ← mul_assoc,mul_assoc _ (azimuth z b),he,mul_one]
  unfold cosine
  rw [neg_neg]
  cases hi : b i <;> cases hj : b j <;> simp [hi,hj] at hd ⊢

lemma pair_bits (ψ : State V) {i j : V} (hij : i ≠ j) (b : V → Bool) :
    (operators V).pair ψ i j b = (Shape.diff i j b) • ψ (flip i j b) := by
  change X i (X j ψ) b + Y i (Y j ψ) b = _
  rw [X_apply,X_apply,Y_apply,Y_apply,show toggle i b j = b j by simp [toggle,hij.symm],← mul_assoc]
  unfold Shape.diff flip
  cases b i <;> cases b j <;> simp [phase,Complex.I_mul_I,two_smul]

namespace Shape
variable (s : Shape V) {G : Graph V} (m : Matching G)

def raw (z : V → ℂ) : State V :=
  WithLp.toLp 2 fun b => s.amp m.edges b • azimuth z b

def state (z : V → ℂ) : State V :=
  (Real.sqrt (Fintype.card (V → Bool) : ℝ))⁻¹ • s.raw m z

private lemma scale_id : let c : ℝ := Fintype.card (V → Bool); (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ * c = 1 := by
  have h : (0 : ℝ) < Fintype.card (V → Bool) := by exact_mod_cast Fintype.card_pos
  dsimp
  rw [← mul_inv,← sq,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

theorem state_unit (loopless : ∀ i, G.q i i = 0) (hz : ∀ i, ‖z i‖ = 1) :
    ‖s.state m z‖ = 1 := by
  have he : inner ℝ (s.raw m z) (s.raw m z) = (Fintype.card (V → Bool) : ℝ) := by
    rw [PiLp.inner_apply,← s.norm_amp m loopless]
    refine Finset.sum_congr rfl fun b _ => ?_
    change inner ℝ (s.amp m.edges b • azimuth z b) (s.amp m.edges b • azimuth z b) = _
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,azimuth_unit hz]
    ring
  have h : inner ℝ (s.state m z) (s.state m z) = 1 := by
    rw [state,real_inner_smul_left,real_inner_smul_right,he,← mul_assoc]
    exact scale_id (V := V)
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (s.state m z)]

theorem pair_expectation (loopless : ∀ i, G.q i i = 0) (hz : ∀ i, ‖z i‖ = 1)
    {i j : V} (hij : i ≠ j) :
    inner ℝ (s.state m z) ((operators V).pair (s.state m z) i j) =
      -(cosine z i j * ∏ e ∈ m.edges, s.gain i j e) := by
  have he : inner ℝ (s.raw m z) ((operators V).pair (s.raw m z) i j) =
      -cosine z i j * ((Fintype.card (V → Bool) : ℝ) * ∏ e ∈ m.edges, s.gain i j e) := by
    rw [PiLp.inner_apply,← s.flip_sum m loopless hij,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pair_bits _ hij,real_inner_smul_right]
    change _ * inner ℝ (s.amp m.edges b • azimuth z b)
      (s.amp m.edges (flip i j b) • azimuth z (flip i j b)) = _
    rw [real_inner_smul_left,real_inner_smul_right]
    by_cases h : b i = b j
    · simp [diff,h]
    rw [direction hz hij h]
    ring
  have hlin : ∀ r : ℝ, (operators V).pair (r • s.raw m z) i j =
      r • (operators V).pair (s.raw m z) i j := by
    intro r
    simp only [Pauli.pair,map_smul,smul_add]
  rw [state,hlin,real_inner_smul_left,real_inner_smul_right,he]
  have hs := scale_id (V := V)
  dsimp only at hs
  linarith only [congrArg (fun t => cosine z i j * (∏ e ∈ m.edges, s.gain i j e) * t) hs]

end Shape
end QuantumXY.Qubit
end
end

section
-- QuantumXY.BlockGain
/-! Collapse the product of factors to the one or two blocks meeting
the observed edge. -/
noncomputable section
namespace QuantumXY.Qubit
open Refined
variable {V : Type*} [Fintype V] {G : Graph V}
  (m : Matching G) (loopless : ∀ i, G.q i i = 0)

lemma flags {i j : V} : m.flag i j = 0 ↔ (i,j) ∉ m.edges ∧ (j,i) ∉ m.edges := by
  classical
  by_cases a : (i,j) ∈ m.edges <;> by_cases b : (j,i) ∈ m.edges <;>
    norm_num [Matching.flag,Matching.dir,a,b]

include loopless in
lemma degree_hit {i : V} {e : V × V} (he : e ∈ m.edges) (hi : hit i e) :
    m.degree i = 1 := by
  have hh : ∃ j, m.flag i j ≠ 0 := by
    obtain ⟨k,j⟩ := e
    change k = i ∨ j = i at hi
    rcases hi with h | h
    · subst k
      exact ⟨j,fun h => ((flags m).mp h).1 he⟩
    subst j
    exact ⟨k,fun h => ((flags m).mp h).2 he⟩
  obtain ⟨j,hj⟩ := hh
  have h := Finset.single_le_sum (f := m.flag i) (fun k _ => m.nonneg i k) (Finset.mem_univ j)
  rw [(m.capacity loopless i j).resolve_left hj] at h
  exact le_antisymm (m.degree_le loopless i) h

lemma degree_miss {i : V} (h : ∀ e ∈ m.edges, ¬hit i e) : m.degree i = 0 := by
  refine Finset.sum_eq_zero fun j _ => (flags m).mpr ⟨?_,?_⟩
  · exact fun he => h (i,j) he (Or.inl rfl)
  · exact fun he => h (j,i) he (Or.inr rfl)

private lemma alone {i : V} {e : V × V} (he : e ∈ m.edges) (hi : hit i e)
    {f : V × V} (hf : f ∈ m.edges) (hne : f ≠ e) : ¬hit i f := by
  intro hh
  exact hne (m.disjoint f hf e he (by unfold hit at hi hh; unfold touch; grind))

include loopless in
open Classical in
private lemma site_product (i : V) (r : ℝ) :
    (∏ e ∈ m.edges, if hit i e then r else 1) = 1 + (r-1)*m.degree i := by
  by_cases h : ∃ e ∈ m.edges, hit i e
  · obtain ⟨e,he,hi⟩ := h
    rw [Finset.prod_eq_single_of_mem e he,if_pos hi,degree_hit m loopless he hi]
    · ring
    exact fun f hf hn => if_neg (alone m he hi hf hn)
  push Not at h
  rw [Finset.prod_eq_one (fun e he => if_neg (h e he)),degree_miss m h]
  ring

namespace Shape
variable (s : Shape V)

include loopless in
theorem external_sites {i j : V} (hij : i ≠ j) (h : m.flag i j = 0)
    {r t : ℝ} (hp : ∀ e ∈ m.edges, hit i e → s.low e * s.high e = r)
    (hq : ∀ e ∈ m.edges, hit j e → s.low e * s.high e = t) :
    (∏ e ∈ m.edges, s.gain i j e) =
      (1+(r-1)*m.degree i)*(1+(t-1)*m.degree j) := by
  classical
  rw [← site_product m loopless i,← site_product m loopless j,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e he => ?_
  have hn : ¬(hit i e ∧ hit j e) := by
    intro ht
    obtain ⟨a,b⟩ := e
    have hh := (flags m).mp h
    unfold hit at ht
    simp only at ht
    grind
  have ht : touch (i,j) e ↔ hit i e ∨ hit j e := by unfold hit touch; grind
  rw [gain,if_neg hn,ht]
  by_cases hi : hit i e
  · have hj : ¬hit j e := fun hj => hn ⟨hi,hj⟩
    simp [hi,hj,hp e he hi]
  by_cases hj : hit j e
  · simp [hi,hj,hq e he hj]
  simp [hi,hj]

include loopless in
theorem external {i j : V} (hij : i ≠ j) (h : m.flag i j = 0)
    {r : ℝ} (hp : ∀ e, s.low e * s.high e = r) :
    (∏ e ∈ m.edges, s.gain i j e) =
      (1+(r-1)*m.degree i)*(1+(r-1)*m.degree j) :=
  external_sites m loopless s hij h (fun e _ _ ↦ hp e) (fun e _ _ ↦ hp e)

theorem internal {i j : V} (h : m.flag i j ≠ 0) {r : ℝ}
    (hi : s.high (i,j)^2 = r) (hj : s.high (j,i)^2 = r) :
    (∏ e ∈ m.edges, s.gain i j e) = r := by
  classical
  have h' : ∃ e ∈ m.edges, hit i e ∧ hit j e ∧ s.high e ^ 2 = r := by
    rcases m.incident i j h with hh | hh
    · exact ⟨(i,j),hh,Or.inl rfl,Or.inr rfl,hi⟩
    exact ⟨(j,i),hh,Or.inr rfl,Or.inl rfl,hj⟩
  obtain ⟨e,he,hei,hej,hr⟩ := h'
  rw [Finset.prod_eq_single_of_mem e he,gain,if_pos ⟨hei,hej⟩,hr]
  intro f hf hn
  have hfi := alone m he hei hf hn
  have hfj := alone m he hej hf hn
  have ht : ¬touch (i,j) f := by unfold hit at hfi hfj; unfold touch; grind
  rw [gain,if_neg (fun k => hfi k.1),if_neg ht]

end Shape
end QuantumXY.Qubit
end
end

section
-- QuantumXY.EnhancedPairValue
/-! The prediction on an edge after drawing the common planar directions.
Across distinct blocks the attenuations multiply. On an internal edge
both attenuations are one and the best local reward is added. -/
noncomputable section
namespace QuantumXY.Qubit
open Matching
variable {V R : Type*} [Fintype V] [NormedAddCommGroup R] [InnerProductSpace ℝ R]
  {G : Graph V} (m : Matching G) (v : V → R) (z : V → ℂ)

def retain (i j : V) :=
  (1-m.outerLoss v i j)*(1-m.outerLoss v j i)

lemma retained_bounds (loopless : ∀ i, G.q i i = 0) (i j : V) :
    0 ≤ retain m v i j ∧ retain m v i j ≤ 1 := by
  have hh : ∀ a b, 0 ≤ 1-m.outerLoss v a b ∧ 1-m.outerLoss v a b ≤ 1 := by
    intro a b
    obtain ⟨hl,hu⟩ := m.outerLoss_bounds v loopless a b
    unfold Refined.δ at hu
    constructor <;> linarith
  exact ⟨mul_nonneg (hh i j).1 (hh j i).1,
    (mul_le_mul (hh i j).2 (hh j i).2 (hh j i).1 zero_le_one).trans_eq (one_mul _)⟩

def planarValue (i j : V) :=
  1 + retain m v i j * cosine z i j +
    m.flag i j * Refined.tentGain (chosen G v i j) (cosine z i j)

end QuantumXY.Qubit
end
end

section
-- QuantumXY.AngularLaw
/-! Average over any common source of planar directions. The predictions
needed from that source consist of two angular moments on each positive
edge. No distribution or collision assumption on matchings is required. -/
noncomputable section
namespace QuantumXY.Qubit
open MeasureTheory
variable {V R Ω : Type*} [Fintype V] [NormedAddCommGroup R] [InnerProductSpace ℝ R]
  {G : Graph V} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {z : Ω → V → ℂ} {v : V → R}

/-- The two remaining moment tests on the angular source. A pointwise
loss of 10⁻⁷ in each expectation fits the implementation allowance. -/
structure Moments (G : Graph V) (v : V → R) (μ : Measure Ω) (z : Ω → V → ℂ) : Prop where
  unit : ∀ ω i, ‖z ω i‖ = 1
  integrable : ∀ i j, Integrable (fun ω => cosine (z ω) i j) μ
  signed : ∀ i j, 0 < Refined.weight G (i,j) →
    signedMoment (corr v i j) - 1/10^7 ≤ ∫ ω, cosine (z ω) i j ∂μ
  tentIntegrable : ∀ i j k, Integrable (fun ω => Refined.tentGain k (cosine (z ω) i j)) μ
  tent : ∀ i j k, 0 < Refined.weight G (i,j) →
    Refined.boostK k * (absoluteMoment (corr v i j) +
      7/10 * Refined.lossK k * (1-(corr v i j)^2)) - 1/10^7 ≤
      ∫ ω, Refined.tentGain k (cosine (z ω) i j) ∂μ

variable (b : Matching G)

lemma avg_integrable (h : Moments G v μ z) (i j : V) :
    Integrable (fun ω => planarValue b v (z ω) i j) μ :=
  ((integrable_const 1).add ((h.integrable i j).const_mul (retain b v i j))).add
    ((h.tentIntegrable i j (Matching.chosen G v i j)).const_mul (b.flag i j))

lemma average_integrable (h : Moments G v μ z) :
    Integrable (fun ω => G.arc (planarValue b v (z ω))) μ := by
  simp only [Refined.arc_sum]
  exact integrable_finsetSum _ (fun e _ => (avg_integrable b h e.1 e.2).const_mul _)

lemma average_eq (h : Moments G v μ z) :
    (∫ ω, G.arc (planarValue b v (z ω)) ∂μ) =
      G.arc (fun i j => 1 + retain b v i j * (∫ ω, cosine (z ω) i j ∂μ) +
        b.flag i j * (∫ ω, Refined.tentGain (Matching.chosen G v i j) (cosine (z ω) i j) ∂μ)) := by
  simp only [Refined.arc_sum]
  rw [integral_finsetSum (f := fun e : V × V => fun ω =>
    Refined.weight G e * planarValue b v (z ω) e.1 e.2) _
      (fun e _ => (avg_integrable b h _ _).const_mul _)]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i,j⟩ _
  rw [integral_const_mul]
  congr 1
  change (∫ ω, planarValue b v (z ω) i j ∂μ) = _
  unfold planarValue
  have hi : Integrable (fun ω => 1 + retain b v i j * cosine (z ω) i j) μ :=
    (integrable_const 1).add ((h.integrable i j).const_mul (retain b v i j))
  rw [integral_add hi
    ((h.tentIntegrable i j (Matching.chosen G v i j)).const_mul (b.flag i j)),
    integral_add (integrable_const 1) ((h.integrable i j).const_mul (retain b v i j)),
    integral_const_mul,integral_const_mul,integral_const]
  simp

/-- The single draw is used for the whole graph. Only positive edges
need to meet the two accuracy targets. -/
theorem average_lower (loopless : ∀ i, G.q i i = 0) (h : Moments G v μ z) :
    b.energy v - 2/10^7 ≤ ∫ ω, G.arc (planarValue b v (z ω)) ∂μ := by
  rw [average_eq b h,← G.arc_const (2/10^7)]
  unfold Matching.energy
  rw [← Graph.arc_sub,Refined.arc_sum,Refined.arc_sum]
  refine Finset.sum_le_sum ?_
  rintro ⟨i,j⟩ _
  rcases (Refined.weight_nonneg G (i,j)).eq_or_lt with he | he
  · rw [← he,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ he.le
  have hp := mul_le_mul_of_nonneg_left (h.signed i j he) (retained_bounds b v loopless i j).1
  have hq := mul_le_mul_of_nonneg_left (h.tent i j (Matching.chosen G v i j) he) (b.nonneg i j)
  have hc : b.flag i j ≤ 1 := by
    rcases b.capacity loopless i j with hf | hf <;> simp [hf]
  change 1 + retain b v i j * signedMoment (corr v i j) +
    b.flag i j * Matching.pairBoost G v i j *
      (absoluteMoment (corr v i j) + 7/10 * Matching.pairLoss G v i j * (1-(corr v i j)^2)) -
        2/10^7 ≤ _
  unfold Matching.pairBoost Matching.pairLoss
  linarith only [hp,hq,hc,(retained_bounds b v loopless i j).2]

end QuantumXY.Qubit
end
end

section
-- QuantumXY.GaussianRounding
/-! A common random direction source for the physical qubit theorem. -/
noncomputable section
namespace QuantumXY.Gaussian
open MeasureTheory

variable {V : Type*} [Fintype V] {a b : EuclideanSpace ℝ V}
  {v : V → EuclideanSpace ℝ V}

lemma project_map (ha : ‖a‖ = 1) : (source V).map (project a) = gaussC := by
  have he := congrArg (Measure.map Prod.fst) (pair_law ha ha rfl)
  rw [Measure.map_map measurable_fst
    ((project a).continuous.measurable.prodMk (project a).continuous.measurable),
    Measure.map_map measurable_fst (correlate _).continuous.measurable] at he
  change (source V).map (project a) = mu2.map Prod.fst at he
  simpa only [mu2,Measure.map_fst_prod,measure_univ,one_smul] using he

def direction (x : ℂ) : ℂ := if x = 0 then 1 else ‖x‖⁻¹ • x

lemma direction_unit (x : ℂ) : ‖direction x‖ = 1 := by
  unfold direction
  split
  · exact norm_one
  next hx => simp [hx]

lemma direction_meas : Measurable direction := by
  unfold direction
  exact Measurable.ite (measurableSet_singleton _) measurable_const
    (measurable_norm.inv.smul measurable_id)

lemma projected_ne (ha : ‖a‖ = 1) : ∀ᵐ g ∂source V, project a g ≠ 0 := by
  apply ae_of_ae_map (project a).continuous.measurable.aemeasurable (p := fun x => x ≠ 0)
  rw [project_map ha]
  exact nonzero

def draw (v : V → EuclideanSpace ℝ V) (g : V → ℂ) (i : V) :=
  direction (project (v i) g)

lemma draw_unit (g : V → ℂ) (i : V) : ‖draw v g i‖ = 1 := direction_unit _

lemma draw_meas (i j : V) : Measurable (fun g => Qubit.cosine (draw v g) i j) := by
  have hm (k : V) : Measurable (fun g => draw v g k) :=
    direction_meas.comp (project (v k)).continuous.measurable
  have hc : Continuous (fun p : ℂ × ℂ => inner ℝ p.1 p.2) := continuous_fst.inner continuous_snd
  exact (hc.measurable.comp ((hm i).prodMk (hm j))).neg

lemma draw_integrable (i j : V) :
    Integrable (fun g => Qubit.cosine (draw v g) i j) (source V) := by
  apply bounded_integral (draw_meas i j)
  intro g
  rw [Qubit.cosine,abs_neg]
  simpa only [draw_unit,one_mul] using abs_real_inner_le_norm (draw v g i) (draw v g j)

private lemma correspondence (hv : ∀ i, ‖v i‖ = 1) (i j : V) :
    ∀ᵐ g ∂source V, Qubit.cosine (draw v g) i j =
      cosine (project (v i) g) (project (-v j) g) := by
  filter_upwards [projected_ne (hv i),projected_ne (hv j)] with g hi hj
  rw [Qubit.cosine,draw,draw,direction,direction,if_neg hi,if_neg hj,project_neg,
    cosine,inner_neg_right,norm_neg,real_inner_smul_left,real_inner_smul_right]
  ring

theorem expectation (hv : ∀ i, ‖v i‖ = 1) (i j : V) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ g, f (Qubit.cosine (draw v g) i j) ∂source V) =
      ∫ p, f (sample (corr v i j) p) ∂mu2 := by
  have he := pair_law (hv i) (show ‖-v j‖ = 1 by rw [norm_neg,hv])
    (show inner ℝ (v i) (-v j) = corr v i j by rw [inner_neg_right,corr])
  have hm := (project (v i)).continuous.measurable.prodMk (project (-v j)).continuous.measurable
  have hk : Measurable (fun p : ℂ × ℂ => f (cosine p.1 p.2)) := hf.comp cosine_meas
  have ht := congrArg (fun μ : Measure (ℂ × ℂ) => ∫ p, f (cosine p.1 p.2) ∂μ) he
  rw [integral_map hm.aemeasurable hk.aestronglyMeasurable,
    integral_map (correlate _).continuous.measurable.aemeasurable hk.aestronglyMeasurable] at ht
  refine Eq.trans (integral_congr_ae ((correspondence hv i j).mono (fun _ h => congrArg f h))) ?_
  exact ht

theorem signed_draw (hv : ∀ i, ‖v i‖ = 1) (i j : V) :
    (∫ g, Qubit.cosine (draw v g) i j ∂source V) = signedMoment (corr v i j) :=
  (expectation hv i j id measurable_id).trans (signed_eq (abs_le.mpr (corr_bounds hv i j)))

theorem absolute_draw (hv : ∀ i, ‖v i‖ = 1) (i j : V) :
    (∫ g, |Qubit.cosine (draw v g) i j| ∂source V) = absoluteMoment (corr v i j) :=
  (expectation hv i j abs continuous_abs.measurable).trans
    (absolute_eq (abs_le.mpr (corr_bounds hv i j)))

end QuantumXY.Gaussian
end
end

section
-- QuantumXY.TentDraw
/-! The improved internal gain has the same exterior payment as a single
Schmidt profile, and a positive bonus at nonzero strength away from collinearity. -/
noncomputable section
namespace QuantumXY.Gaussian
open MeasureTheory Refined

lemma tent_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (k : Fin 270) (hg : Measurable g)
    (hb : ∀ p, |g p| ≤ 1) : Integrable (fun p => tentGain k (g p)) μ :=
  bounded_integral ((tentGain_cont k).measurable.comp hg) fun p => by
    obtain ⟨hl,hu⟩ := tentGain_bounds k (hb p)
    rwa [abs_of_nonneg hl]

set_option maxHeartbeats 500000 in
private lemma tent_expectation {t : ℝ} (ht : |t| ≤ 1) (k : Fin 270) :
    boostK k * (absoluteMoment t + 7/10 * lossK k * (1-t^2)) ≤
      ∫ p, tentGain k (sample t p) ∂mu2 := by
  obtain ⟨hl,hu⟩ := menu_bounds k
  rcases hl.eq_or_lt with h | h
  · have hh : boostK k = 0 := by
      unfold boostK
      rw [show (k.val:ℝ) = 0 by linarith only [h],mul_zero,zero_div]
    rw [hh,zero_mul]
    exact integral_nonneg fun p => (tentGain_bounds k (sample_le t p)).1
  obtain ⟨ha,hb,hc,hd,he⟩ := windows h hu
  have ht' : 0 ≤ 1-t^2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  have hi : Integrable (fun p => |sample t p|) mu2 :=
    (bounded_integral (sample_meas t) (sample_le t)).abs
  have hw := (wedge_integrable ha (hb.trans hc) t).const_mul (height₀ ((k.val:ℝ)/1000))
  have hw' := (wedge_integrable (ha.trans_le hb) hc t).const_mul (height₁ ((k.val:ℝ)/1000))
  have hs := hi.const_mul (boostK k)
  have hm := integral_mono ((hs.add hw').add hw)
    (tent_integrable k (sample_meas t) (sample_le t)) (fun p => wedges_le k (sample t p) rfl h hu)
  rw [integral_add' (hs.add hw') hw, integral_add' hs hw',
    integral_const_mul, integral_const_mul, integral_const_mul, absolute_eq ht] at hm
  refine le_trans ?_ hm
  have hp := mul_le_mul_of_nonneg_right (area k rfl h hu) ht'
  have hg := mul_le_mul_of_nonneg_left (wedge_lower ht ha (hb.trans hc)) hd
  have hf := mul_le_mul_of_nonneg_left (wedge_lower ht (ha.trans_le hb) hc) he
  linarith only [hp,hg,hf]

theorem tent_draw {V : Type*} [Fintype V] {v : V → EuclideanSpace ℝ V}
    (hv : ∀ i, ‖v i‖ = 1) (i j : V) (k : Fin 270) :
    boostK k * (absoluteMoment (corr v i j) + 7/10 * lossK k * (1-(corr v i j)^2)) ≤
      ∫ g, tentGain k (Qubit.cosine (draw v g) i j) ∂source V := by
  rw [expectation hv i j (tentGain k) (tentGain_cont k).measurable]
  exact tent_expectation (abs_le.mpr (corr_bounds hv i j)) k

end QuantumXY.Gaussian
end
end

section
-- QuantumXY.BoostLaw
/-! The enhanced observable fits the same bounded, Lipschitz comparison
as the original signed cosine. -/
noncomputable section
namespace QuantumXY.Gaussian
open MeasureTheory Refined
variable {V : Type*} [Fintype V] {v : V → EuclideanSpace ℝ V}

lemma tent_abs (k : Fin 270) (x : ℝ) (hx : |x| ≤ 1) : |tentGain k x| ≤ 1 := by
  obtain ⟨hl,hu⟩ := tentGain_bounds k hx
  rwa [abs_of_nonneg hl]

theorem moments (G : Graph V) (hv : ∀ i, ‖v i‖ = 1) :
    Qubit.Moments G v (source V) (draw v) where
  unit := draw_unit
  integrable := draw_integrable
  signed i j _ := by rw [signed_draw hv]; exact sub_le_self _ (by norm_num)
  tentIntegrable i j k := by
    apply tent_integrable k (draw_meas (v := v) i j)
    intro g
    rw [Qubit.cosine,abs_neg]
    simpa only [draw_unit,one_mul] using abs_real_inner_le_norm (draw v g i) (draw v g j)
  tent i j k _ := (sub_le_self _ (by norm_num)).trans (tent_draw hv i j k)

end QuantumXY.Gaussian
end
end

section
-- QuantumXY.Tickets
/-! Rounding a finite law to a table addressed by fair bits. Round every
discounted mass upwards. The discount pays for at most one extra word
per symbol. -/
noncomputable section
namespace QuantumXY.Dyadic
open MeasureTheory
open scoped ENNReal

def fair (k : ℕ) : Measure (Word k) :=
  (((2^k : ℕ) : ℝ≥0∞))⁻¹ • Measure.count

instance (k : ℕ) : IsProbabilityMeasure (fair k) where
  measure_univ := by
    have hu : Measure.count (Set.univ : Set (Word k)) = ((2^k : ℕ) : ℝ≥0∞) := by
      simpa only [Finset.coe_univ,Finset.card_univ,Fintype.card_fin] using
        Measure.count_apply_finset (Finset.univ : Finset (Word k))
    rw [fair, Measure.smul_apply, smul_eq_mul, hu,
      ENNReal.inv_mul_cancel (by positivity) (by finiteness)]

lemma fair_mass {k : ℕ} (s : Finset (Word k)) :
    (fair k).real (s : Set (Word k)) = (s.card:ℝ) / (2:ℝ)^k := by
  rw [Measure.real, fair, Measure.smul_apply, smul_eq_mul, Measure.count_apply_finset]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  ring

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Nonempty α] in
lemma total (μ : Measure α) [IsProbabilityMeasure μ] : ∑ a, μ.real {a} = 1 := by
  have he := integral_fintype (μ := μ) (f := fun _ => (1:ℝ)) Integrable.of_finite
  simp only [smul_eq_mul,mul_one,integral_const,probReal_univ] at he
  exact he.symm

def request (K : ℕ) (u : α → ℕ) (a : α) := ⌈(1-1/(K:ℝ)) * u a⌉₊

def Covers (μ : Measure α) (K : ℕ) (u : α → ℕ) : Prop :=
  ∀ a, (2:ℝ)^bits α K * μ.real {a} ≤ u a ∧
    (u a:ℝ) ≤ (2:ℝ)^bits α K * μ.real {a} + 2

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma word_bounds (K : ℕ) (hK : 0 < K) :
    4*K*Fintype.card α < 2^bits α K ∧ 2^bits α K ≤ 8*K*Fintype.card α := by
  refine ⟨Nat.lt_pow_succ_log_self (by decide : 1 < 2) _,?_⟩
  rw [bits,pow_succ]
  have hc : 0 < Fintype.card α := Fintype.card_pos
  have h := Nat.pow_log_le_self 2 (by positivity : 4*K*Fintype.card α ≠ 0)
  linarith

omit [Nonempty α] [MeasurableSingletonClass α] in
theorem covers_exist (μ : Measure α) (K : ℕ) : ∃ u, Covers μ K u := by
  refine ⟨fun a => ⌈(2:ℝ)^bits α K * μ.real {a}⌉₊, fun a => ⟨Nat.le_ceil _,?_⟩⟩
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)

theorem enough (μ : Measure α) [IsProbabilityMeasure μ] {K : ℕ} (hK : 0 < K)
    {u : α → ℕ} (hu : Covers μ K u) : ∑ a, request K u a ≤ 2^(bits α K) := by
  have hp : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hq : 0 ≤ 1 - 1/(K:ℝ) := by rw [sub_nonneg]; exact div_le_one_of_le₀ hp (by linarith)
  have he : 4 * (K:ℝ) * (Fintype.card α : ℝ) ≤ (2:ℝ)^(bits α K) := by
    exact_mod_cast (word_bounds (α := α) K hK).1.le
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat]
  have hreq (a : α) : (request K u a : ℝ) ≤
      ((1-1/(K:ℝ)) * 2^bits α K) * μ.real {a} + 3 := by
    unfold request
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    have hl := mul_le_mul_of_nonneg_left (hu a).2 hq
    linarith only [hl,show 0 ≤ 1/(K:ℝ) by positivity]
  refine (Finset.sum_le_sum (fun a _ => hreq a)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,total,mul_one,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  field_simp
  nlinarith [show 0 ≤ (K:ℝ)*Fintype.card α by positivity]

private lemma allocate {k : ℕ} (n : α → ℕ) (hn : ∑ a, n a ≤ 2^k) :
    ∃ c : Word k → α, ∀ a, (n a : ℝ)/(2:ℝ)^k ≤ ((fair k).map c).real {a} := by
  classical
  have hcard : Fintype.card (Σ a, Fin (n a)) ≤ Fintype.card (Word k) := by simpa using hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let c : Word k → α := fun w =>
    if h : ∃ t, e t = w then (Classical.choose h).1 else Classical.arbitrary α
  have hc (t) : c (e t) = t.1 := by
    have h : ∃ s, e s = e t := ⟨t,rfl⟩
    rw [show c (e t) = (Classical.choose h).1 by simp only [c,dif_pos h]]
    exact congrArg Sigma.fst (e.injective (Classical.choose_spec h))
  refine ⟨c,fun a => ?_⟩
  let m : Fin (n a) ↪ Word k := ⟨fun i => e ⟨a,i⟩,fun i j h => by
    have he : (⟨a,i⟩ : Σ x, Fin (n x)) = ⟨a,j⟩ := e.injective h
    simpa using he⟩
  have hsub : (↑(Finset.univ.map m) : Set (Word k)) ⊆ c ⁻¹' {a} := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hw
    exact hc ⟨a,i⟩
  rw [measureReal_def,Measure.map_apply (measurable_of_countable c) (measurableSet_singleton a)]
  refine le_trans ?_ (measureReal_mono (μ := fair k) hsub)
  rw [fair_mass,Finset.card_map,Finset.card_univ,Fintype.card_fin]

omit [Nonempty α] [MeasurableSingletonClass α] in
theorem any_assignment (μ : Measure α) {K : ℕ} (hK : 0 < K) {u : α → ℕ}
    (hu : Covers μ K u) (c : Word (bits α K) → α)
    (hc : ∀ a, (request K u a : ℝ)/(2:ℝ)^bits α K ≤ ((fair (bits α K)).map c).real {a}) :
    ∀ a, (1-1/(K:ℝ))*μ.real {a} ≤ ((fair (bits α K)).map c).real {a} := by
  have hp : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hq : 0 ≤ 1 - 1/(K:ℝ) := by rw [sub_nonneg]; exact div_le_one_of_le₀ hp (by linarith)
  intro a
  refine le_trans ?_ (hc a)
  rw [le_div_iff₀ (by positivity),mul_assoc,mul_comm (μ.real {a})]
  exact (mul_le_mul_of_nonneg_left (hu a).1 hq).trans (Nat.le_ceil _)

/-- One-sided counts can be obtained from absolute approximations. The
ceilings need only be taken on the supplied rational numbers. -/
def estimate (t : α → ℚ) (a : α) : ℕ := ⌈t a + 1/2⌉₊

omit [Nonempty α] [MeasurableSingletonClass α] in
theorem covers_of_estimate (μ : Measure α) (K : ℕ) (t : α → ℚ)
    (ht : ∀ a, |(t a : ℝ) - 2^bits α K * μ.real {a}| ≤ 1/2) :
    Covers μ K (estimate t) := by
  intro a
  obtain ⟨hl,hu⟩ := abs_le.mp (ht a)
  have he : 0 ≤ (t a : ℝ) + 1/2 := by
    linarith only [hl,show 0 ≤ (2:ℝ)^bits α K * μ.real {a} by positivity]
  have hp : (0:ℚ) ≤ t a + 1/2 := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact he
  have hh : (t a:ℝ) + 1/2 ≤ estimate t a := by
    have h := (Rat.cast_le (K := ℝ)).mpr (Nat.le_ceil (t a + 1/2))
    push_cast at h
    exact h
  have hk : (estimate t a:ℝ) < (t a:ℝ) + 1/2 + 1 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr (Nat.ceil_lt_add_one hp)
    push_cast at h
    exact h
  constructor <;> linarith

theorem from_counts (μ : Measure α) [IsProbabilityMeasure μ] {K : ℕ} (hK : 0 < K)
    {u : α → ℕ} (hu : Covers μ K u) :
    ∃ c : Word (bits α K) → α, ∀ a, (1-1/(K:ℝ))*μ.real {a} ≤
      ((fair (bits α K)).map c).real {a} := by
  obtain ⟨c,hc⟩ := allocate _ (enough μ hK hu)
  exact ⟨c,any_assignment μ hK hu c hc⟩

theorem table (μ : Measure α) [IsProbabilityMeasure μ] {K : ℕ} (hK : 0 < K) :
    ∃ c : Word (bits α K) → α, ∀ a, (1-1/(K:ℝ))*μ.real {a} ≤
      ((fair (bits α K)).map c).real {a} := by
  obtain ⟨u,hu⟩ := covers_exist μ K
  exact from_counts μ hK hu

end QuantumXY.Dyadic
end
end

section
-- QuantumXY.DyadicLaw
/-! The table is used independently at each vertex. A coordinatewise
domination bound gives an additive error for any bounded observable. -/
noncomputable section
namespace QuantumXY.Dyadic
open MeasureTheory
variable {V α : Type*} [Fintype V] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

def iid (V : Type*) [Fintype V] (μ : Measure α) := Measure.pi fun _ : V => μ
instance (μ : Measure α) [IsProbabilityMeasure μ] : IsProbabilityMeasure (iid V μ) := by
  unfold iid
  infer_instance

variable {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {K : ℕ}

omit [Fintype α] [MeasurableSingletonClass α] in
lemma atom (μ : Measure α) [IsProbabilityMeasure μ] (x : V → α) :
    (iid V μ).real {x} = ∏ i, μ.real {x i} := by
  have he : ({x} : Set (V → α)) = Set.univ.pi (fun i => {x i}) := by
    ext y
    simp [funext_iff]
  rw [Measure.real,he,iid,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

omit [Fintype α] [MeasurableSingletonClass α] in
lemma dominate (hK : 0 < K) (h : ∀ a, (1-1/(K:ℝ))*μ.real {a} ≤ ν.real {a}) (x : V → α) :
    (1-(Fintype.card V:ℝ)/K)*(iid V μ).real {x} ≤ (iid V ν).real {x} := by
  have hp : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hs : 1/(K:ℝ) ≤ 1 := div_le_one_of_le₀ hp (by linarith)
  have he : 1-(Fintype.card V:ℝ)/K ≤ (1-1/(K:ℝ))^Fintype.card V := by
    simpa only [sub_eq_add_neg,mul_neg,← mul_div_assoc,mul_one] using
      one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -(1/(K:ℝ))) (Fintype.card V)
  refine (mul_le_mul_of_nonneg_right he measureReal_nonneg).trans ?_
  rw [atom,atom,← Finset.card_univ,← Finset.prod_const,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun i _ => mul_nonneg (sub_nonneg.mpr hs) measureReal_nonneg)
    (fun i _ => h (x i))

lemma compare (hK : 0 < K) (h : ∀ a, (1-1/(K:ℝ))*μ.real {a} ≤ ν.real {a})
    (F : (V → α) → ℝ) (hb : ∀ x, |F x| ≤ 1) :
    (∫ x, F x ∂iid V μ) - 2*((Fintype.card V:ℝ)/K) ≤ ∫ x, F x ∂iid V ν := by
  classical
  let d : ℝ := (Fintype.card V:ℝ)/K
  have hp : 0 ≤ d := by unfold d; positivity
  have hl : (1-d)*(∫ x, 1 + F x ∂iid V μ) ≤ ∫ x, 1 + F x ∂iid V ν := by
    rw [integral_fintype Integrable.of_finite,integral_fintype Integrable.of_finite,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [smul_eq_mul,smul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (dominate hK h x) (by linarith [(abs_le.mp (hb x)).1])
  have hu : (∫ x, F x ∂iid V μ) ≤ 1 := by
    have hh := integral_mono (μ := iid V μ) (f := F) Integrable.of_finite (integrable_const 1)
      (fun x => (abs_le.mp (hb x)).2)
    simpa using hh
  rw [integral_add (integrable_const 1) (show Integrable F (iid V μ) from Integrable.of_finite),
    integral_add (integrable_const 1) (show Integrable F (iid V ν) from Integrable.of_finite)] at hl
  simp only [integral_const,probReal_univ,one_smul] at hl
  change _ - 2*d ≤ _
  linarith only [hl,mul_le_mul_of_nonneg_left hu hp]

variable {β : Type*} [MeasurableSpace β]

omit [Fintype α] [MeasurableSingletonClass α] in
lemma change_law (ρ : Measure β) [IsProbabilityMeasure ρ] (q : β → α) (hq : Measurable q)
    (F : (V → α) → ℝ) (hf : Measurable F) :
    (∫ x, F x ∂iid V (ρ.map q)) =
      ∫ x, F (fun i => q (x i)) ∂iid V ρ := by
  have he : (iid V ρ).map (fun x i => q (x i)) = iid V (ρ.map q) :=
    Measure.pi_map_pi (μ := fun _ => ρ) (f := fun _ => q) (fun _ => hq.aemeasurable)
  rw [← he,integral_map _ hf.aestronglyMeasurable]
  exact (measurable_pi_iff.mpr (fun i => hq.comp (measurable_pi_apply i))).aemeasurable

end QuantumXY.Dyadic
end
end

section
-- QuantumXY.Grid
/-! A rational square grid for each complex Gaussian coordinate.
Points beyond the cutoff are sent to zero. A quadratic envelope controls
the cost of this truncation without a tail probability estimate. -/
noncomputable section
namespace QuantumXY.Grid
open MeasureTheory
variable (K : ℕ)

def clamp (m : ℕ) : Axis K := ⟨min m (2*K*K),Nat.lt_succ_of_le (min_le_right _ _)⟩
def bin (r : ℝ) : Axis K := clamp K ⌊(r+K)*K⌋₊
def coord (p : Axis K) : ℝ := ((p.val:ℝ) - K*K)/K

def encode (z : ℂ) : Cell K :=
  if max |z.re| |z.im| ≤ K then (bin K z.re,bin K z.im) else (clamp K (K*K),clamp K (K*K))

def decode (p : Cell K) : ℂ := ⟨coord K p.1,coord K p.2⟩

lemma bin_meas : Measurable (bin K) :=
  (measurable_of_countable (clamp K)).comp (by fun_prop :
    Measurable (fun r : ℝ => ⌊(r+K)*K⌋₊))

lemma encode_meas : Measurable (encode K) := by
  unfold encode
  have hm : Measurable (fun z : ℂ => max |z.re| |z.im|) := by fun_prop
  apply Measurable.ite (measurableSet_le hm measurable_const)
  · exact ((bin_meas K).comp Complex.measurable_re).prodMk ((bin_meas K).comp Complex.measurable_im)
  exact measurable_const

variable {K}

lemma coord_error (hK : 0 < K) {r : ℝ} (hr : |r| ≤ K) :
    |r - coord K (bin K r)| ≤ 1 / (K:ℝ) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  have hp : (0:ℝ) < K := by positivity
  have ha : 0 ≤ (r+K)*K := mul_nonneg (by linarith) hp.le
  have hb : ⌊(r+K)*K⌋₊ ≤ 2*K*K := Nat.floor_le_of_le (by push_cast; nlinarith)
  simp only [coord,bin,clamp,min_eq_left hb]
  rw [sub_div' hp.ne',abs_div,abs_of_pos hp,div_le_div_iff_of_pos_right hp,abs_le]
  constructor <;> linarith only [Nat.floor_le ha,Nat.lt_floor_add_one ((r+K)*K)]

lemma quantize_error (hK : 0 < K) (z : ℂ) :
    ‖z - decode K (encode K z)‖ ≤ (2+‖z‖^2)/K := by
  have hp : (0:ℝ) < K := by positivity
  unfold encode
  split
  next h =>
    rw [max_le_iff] at h
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re,Complex.sub_im,decode]
    refine (add_le_add (coord_error hK h.1)
      (coord_error hK h.2)).trans ?_
    rw [← add_div,div_le_div_iff_of_pos_right hp]
    linarith [sq_nonneg ‖z‖]
  next h =>
    have hz : coord K (clamp K (K*K)) = 0 := by
      have hm : K*K ≤ 2*K*K := by nlinarith
      simp [coord,clamp,min_eq_left hm]
    have he : decode K (clamp K (K*K),clamp K (K*K)) = 0 := by
      apply Complex.ext <;> simp [decode,hz]
    rw [he,sub_zero,le_div_iff₀ hp]
    have hg : (K:ℝ) < ‖z‖ := lt_of_not_ge fun h' => h <| max_le
      ((Complex.abs_re_le_norm z).trans h') ((Complex.abs_im_le_norm z).trans h')
    nlinarith [norm_nonneg z]

end QuantumXY.Grid
end
end

section
-- QuantumXY.PhaseError
/-! A small projected vector is charged through its inverse radius.
The expected inverse radius of one standard complex Gaussian is √π. -/
noncomputable section
namespace QuantumXY.Gaussian
open Real MeasureTheory Set

lemma radius_phase (z : ℂ) : ‖z‖ • direction z = z := by
  by_cases h : z = 0
  · simp [h]
  rw [direction,if_neg h,smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

lemma phase_dist (x y : ℂ) :
    ‖x‖ * ‖direction x - direction y‖ ≤ 2*‖x-y‖ := by
  have he : ‖x‖ • (direction x - direction y) =
      (x-y) + (‖y‖-‖x‖) • direction y := by
    rw [smul_sub,radius_phase,sub_smul,radius_phase]
    abel
  have hn := norm_add_le (x-y) ((‖y‖-‖x‖) • direction y)
  rw [← he,norm_smul,Real.norm_eq_abs,abs_norm,norm_smul,direction_unit,mul_one,
    Real.norm_eq_abs,abs_sub_comm] at hn
  linarith only [hn,abs_norm_sub_norm_le x y]

lemma phase_stability {x : ℂ} (hx : x ≠ 0) (y : ℂ) {δ : ℝ} (hd : 0 < δ) :
    ‖direction x - direction y‖ ≤ 2*δ*‖x‖⁻¹ + 2/δ*‖x-y‖ := by
  have hp := norm_pos_iff.mpr hx
  rcases le_total ‖x‖ δ with h | h
  · have hn := norm_sub_le (direction x) (direction y)
    rw [direction_unit,direction_unit] at hn
    refine hn.trans (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [← div_eq_mul_inv,le_div_iff₀ hp]
    linarith
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm]
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (phase_dist x y)

lemma inverse_mean : (∫ z, ‖z‖⁻¹ ∂gaussC) = √π := by
  rw [integral_gaussC_radial (fun r => r⁻¹) (by fun_prop)]
  have he : (∫ r in Ioi (0 : ℝ), r * Real.exp (-r^2) * r⁻¹) =
      ∫ r in Ioi (0 : ℝ), Real.exp (-1 * r^2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have h : 0 < r := hr
    rw [neg_one_mul]
    field_simp
  rw [he,integral_gaussian_Ioi,div_one]
  ring

variable {V : Type*} [Fintype V] {v : EuclideanSpace ℝ V}

lemma inverse_projection (hv : ‖v‖ = 1) :
    (∫ g, ‖project v g‖⁻¹ ∂source V) = √π := by
  have hm : Measurable (fun z : ℂ => ‖z‖⁻¹) := measurable_norm.inv
  rw [← integral_map (project v).continuous.measurable.aemeasurable hm.aestronglyMeasurable,
    project_map hv,inverse_mean]

lemma inverse_integrable (hv : ‖v‖ = 1) :
    Integrable (fun g => ‖project v g‖⁻¹) (source V) :=
  Integrable.of_integral_ne_zero (by rw [inverse_projection hv]; positivity)

end QuantumXY.Gaussian
end
end

section
-- QuantumXY.GridCost
/-! The mean loss of one rounded planar direction. -/
noncomputable section
namespace QuantumXY.Grid
open Gaussian MeasureTheory Real
variable {V : Type*} [Fintype V] {K : ℕ}

def quantize (K : ℕ) (g : V → ℂ) (i : V) := decode K (encode K (g i))

omit [Fintype V] in
lemma quantize_meas (K : ℕ) : Measurable (quantize (V := V) K) :=
  by
    apply measurable_pi_iff.mpr
    intro i
    have hm : Measurable (fun g : V → ℂ => g i) := measurable_pi_apply i
    exact (measurable_of_countable (decode K)).comp ((encode_meas K).comp hm)

def cost (g : V → ℂ) : ℝ := ∑ i, (2+‖g i‖^2)

lemma cost_mean : (∫ g, cost g ∂source V) = (Fintype.card V : ℝ)*3 := by
  have he (i : V) : (∫ g, ‖g i‖^2 ∂source V) = 1 := by
    have hm : MeasurePreserving (Function.eval i) (source V) gaussC :=
      measurePreserving_eval (fun _ : V => gaussC) i
    have hi := integral_map (μ := source V) hm.measurable.aemeasurable
      (show Measurable (fun z : ℂ => ‖z‖^2) by fun_prop).aestronglyMeasurable
    rw [hm.map_eq] at hi
    have hh : radius (2*1) = 1 := by rw [radius_even]; norm_num
    exact hi.symm.trans hh
  have hn (i : V) : Integrable (fun g : V → ℂ => ‖g i‖^2) (source V) :=
    Integrable.of_integral_ne_zero (by rw [he]; norm_num)
  unfold cost
  rw [integral_finsetSum (f := fun i (g : V → ℂ) => 2+‖g i‖^2) _ (fun i _ => (integrable_const 2).add (hn i))]
  simp_rw [integral_add (integrable_const 2) (hn _),he,integral_const,probReal_univ,one_smul]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

lemma cost_integrable : Integrable cost (source V) := by
  cases isEmpty_or_nonempty V with
  | inl h => simp
  | inr h =>
    apply Integrable.of_integral_ne_zero
    rw [cost_mean]
    positivity

lemma project_error (hK : 0 < K) {u : EuclideanSpace ℝ V} (hu : ‖u‖ = 1) (g : V → ℂ) :
    ‖project u g - project u (quantize K g)‖ ≤ cost g / K := by
  rw [← map_sub]
  change ‖∑ i, u i • (g i - quantize K g i)‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  rw [cost,Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul]
  have hi := (PiLp.norm_apply_le u i).trans_eq hu
  exact (mul_le_of_le_one_left (norm_nonneg _) hi).trans (quantize_error hK (g i))

lemma size_pos (V : Type*) [Fintype V] : 0 < size V := by unfold size; positivity

lemma size_bound : (Fintype.card V : ℝ) / size V ≤ 1 / 10^20 := by
  unfold size
  push_cast
  field_simp
  linarith

def penalty (u : EuclideanSpace ℝ V) (g : V → ℂ) :=
  2*(1/10^9)*‖project u g‖⁻¹ + 2/(1/10^9)*(cost g / size V)

variable {u : EuclideanSpace ℝ V}

lemma penalty_integrable (hu : ‖u‖ = 1) : Integrable (penalty u) (source V) :=
  ((inverse_integrable hu).const_mul _).add ((cost_integrable.div_const _).const_mul _)

lemma penalty_le (hu : ‖u‖ = 1) :
    (∫ g, penalty u g ∂source V) ≤ 1/10^8 := by
  unfold penalty
  rw [integral_add ((inverse_integrable hu).const_mul _)
      ((cost_integrable.div_const _).const_mul _),integral_const_mul,
    integral_const_mul,integral_div,inverse_projection hu,cost_mean]
  have hh : √π ≤ 2 := by
    rw [Real.sqrt_le_iff]
    constructor <;> linarith [Real.pi_lt_four]
  rw [mul_comm (Fintype.card V : ℝ) 3,mul_div_assoc]
  linarith only [hh,size_bound (V := V)]

lemma direction_error (hu : ‖u‖ = 1) :
    ∀ᵐ g ∂source V, ‖direction (project u g) - direction (project u (quantize (size V) g))‖ ≤
      penalty u g := by
  filter_upwards [projected_ne hu] with g hg
  exact (phase_stability hg _ (by norm_num : (0:ℝ) < 1/10^9)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (project_error (size_pos V) hu g)
      (by norm_num)))

end QuantumXY.Grid
end
end

section
-- QuantumXY.GridMoments
/-! Uniform first-moment estimates for both angular observables under
coordinatewise quantization. No union bound over the graph is needed. -/
noncomputable section
namespace QuantumXY.Grid
open Gaussian MeasureTheory

lemma cosine_diff {x y u w : ℂ} (hy : ‖y‖ = 1) (hu : ‖u‖ = 1) :
    |-inner ℝ x y - -inner ℝ u w| ≤ ‖x-u‖ + ‖y-w‖ := by
  have he : -inner ℝ x y - -inner ℝ u w =
      -(inner ℝ (x-u) y + inner ℝ u (y-w)) := by
    rw [inner_sub_left,inner_sub_right]
    ring
  rw [he,abs_neg]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [hy,mul_one] using abs_real_inner_le_norm (x-u) y
  simpa only [hu,one_mul] using abs_real_inner_le_norm u (y-w)

variable {V : Type*} [Fintype V] {v : V → EuclideanSpace ℝ V}

def observable (v : V → EuclideanSpace ℝ V) (i j : V) (g : V → ℂ) :=
  Qubit.cosine (draw v g) i j

lemma bound (i j : V) (g : V → ℂ) : |observable v i j g| ≤ 1 := by
  rw [observable,Qubit.cosine,abs_neg]
  simpa only [draw_unit,one_mul] using abs_real_inner_le_norm (draw v g i) (draw v g j)

lemma grid_mean (hv : ∀ i, ‖v i‖ = 1) (i j : V) (f : ℝ → ℝ)
    (hf : Measurable f) (hf1 : ∀ t, |t| ≤ 1 → |f t| ≤ 1)
    (lip : ∀ r s, f r - f s ≤ |r-s|) :
    (∫ g, f (observable v i j g) ∂source V) - 2/10^8 ≤
      ∫ g, f (observable v i j (quantize (size V) g)) ∂source V := by
  have hi := bounded_integral (μ := source V) (hf.comp (draw_meas (v := v) i j))
    (fun g => hf1 _ (bound i j g))
  have hj := bounded_integral (μ := source V)
    ((hf.comp (draw_meas (v := v) i j)).comp (quantize_meas (size V)))
    (fun g => hf1 _ (bound i j _))
  have he : ∀ᵐ g ∂source V, f (observable v i j g) -
      f (observable v i j (quantize (size V) g)) ≤ penalty (v i) g + penalty (v j) g := by
    filter_upwards [direction_error (hv i),direction_error (hv j)] with g h₁ h₂
    exact (lip _ _).trans ((cosine_diff (draw_unit (v := v) g j)
      (draw_unit (v := v) (quantize (size V) g) i)).trans (add_le_add h₁ h₂))
  have hu := integral_mono_ae
    (f := fun g => f (observable v i j g) - f (observable v i j (quantize (size V) g)))
    (g := fun g => penalty (v i) g + penalty (v j) g) (hi.sub hj)
    ((penalty_integrable (hv i)).add (penalty_integrable (hv j))) he
  rw [integral_sub (f := fun g => f (observable v i j g))
      (g := fun g => f (observable v i j (quantize (size V) g))) hi hj,
    integral_add (penalty_integrable (hv i)) (penalty_integrable (hv j))] at hu
  linarith only [hu,penalty_le (hv i),penalty_le (hv j)]

end QuantumXY.Grid
end
end

section
-- QuantumXY.FiniteLaw
/-! A single finite lookup table, independent of all weights and SDP
solutions. It is addressed with fresh independent bits at each vertex. -/
noncomputable section
namespace QuantumXY.Grid
open Gaussian MeasureTheory QuantumXY.Dyadic

variable (V : Type*) [Fintype V]

abbrev Book := Letter V → Cell (size V)
abbrev coin := fair (depth V)
abbrev seeds := iid V (coin V)
def bins := gaussC.map (encode (size V))

instance : IsProbabilityMeasure (bins V) :=
  (Measure.isProbabilityMeasure_map_iff (encode_meas (size V)).aemeasurable).mpr inferInstance

theorem random_bits [DecidableEq V] :
    Fintype.card ((V → Letter V) × Word 24) = 2^(Fintype.card V * depth V + 24) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    ← pow_mul,mul_comm (depth V),pow_add]

theorem book_size :
    4*size V*(2*size V*size V+1)^2 < Fintype.card (Letter V) ∧
    Fintype.card (Letter V) ≤ 8*size V*(2*size V*size V+1)^2 := by
  rw [Fintype.card_fin]
  simpa only [Cell,Axis,Fintype.card_prod,Fintype.card_fin,sq] using
    word_bounds (α := Cell (size V)) (size V) (size_pos V)

variable {V}

def Law (c : Book V) : Prop :=
  ∀ a, (1-1/(size V:ℝ))*(bins V).real {a} ≤ ((coin V).map c).real {a}

theorem exists_book (V : Type*) [Fintype V] : ∃ c : Book V, Law c :=
  table (bins V) (size_pos V)

def input (c : Book V) (x : V → Letter V) (i : V) := decode (size V) (c (x i))

variable {v : V → EuclideanSpace ℝ V} {c : Book V}

lemma grid_compare (hc : Law c) (hv : ∀ i, ‖v i‖ = 1) (i j : V) (f : ℝ → ℝ)
    (hf : Measurable f) (hf1 : ∀ t, |t| ≤ 1 → |f t| ≤ 1)
    (lip : ∀ r s, f r - f s ≤ |r-s|) :
    (∫ g, f (observable v i j g) ∂source V) - 1/10^7 ≤
      ∫ x, f (observable v i j (input c x)) ∂seeds V := by
  classical
  have hm := measurable_of_countable c
  have : IsProbabilityMeasure ((coin V).map c) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let F : (V → Cell (size V)) → ℝ := fun x => f (observable v i j (fun k => decode (size V) (x k)))
  have hb : ∀ x, |F x| ≤ 1 := fun x => hf1 _ (bound i j _)
  have hd := Dyadic.compare (μ := bins V) (ν := (coin V).map c) (size_pos V) hc F hb
  unfold bins at hd
  rw [change_law gaussC _ (encode_meas (size V)) F (measurable_of_countable F),
    change_law (coin V) c hm F (measurable_of_countable F)] at hd
  refine le_trans ?_ hd
  change _ ≤ (∫ g, f (observable v i j (quantize (size V) g)) ∂source V) -
    2*((Fintype.card V:ℝ)/size V)
  linarith only [grid_mean hv i j f hf hf1 lip,size_bound (V := V)]

theorem moments (G : Graph V) (hc : Law c) (hv : ∀ i, ‖v i‖ = 1) :
    Qubit.Moments G v (seeds V) (fun x => draw v (input c x)) where
  unit x := draw_unit _
  integrable _ _ := Integrable.of_finite
  signed i j _ := by
    rw [← signed_draw hv i j]
    exact grid_compare hc hv i j id measurable_id (fun _ h => h) (fun _ _ => le_abs_self _)
  tentIntegrable _ _ _ := Integrable.of_finite
  tent i j k _ := by
    refine le_trans (sub_le_sub (tent_draw hv i j k) (le_refl _)) ?_
    exact grid_compare hc hv i j (Refined.tentGain k) (Refined.tentGain_cont k).measurable
      (tent_abs k) (fun x y => (le_abs_self _).trans (Refined.tentGain_lipschitz k x y))

end QuantumXY.Grid
end
end

section
-- QuantumXY.TiltedPacking
/-! The two endpoint shares of a reweighted edge. Their minimum gives
a symmetric matrix whose row sums are at most one. -/
noncomputable section
namespace QuantumXY.Refined

def tiltShare (t a b q r : ℝ) : ℝ :=
  min (q*(100-89*t)/(100-89*a)) (r*(100-89*t)/(100-89*b))

variable {V R : Type*} [Fintype V] [NormedAddCommGroup R] [InnerProductSpace ℝ R]
  (G : Graph V) {v : V → R}

omit [Fintype V] in
lemma tiltWeight_pos (hv : ∀ i, ‖v i‖ = 1) (i j : V) :
    0 < 100-89*corr v i j := by linarith only [(corr_bounds hv i j).2]

lemma tilt_mean (i : V) :
    mean (G.q i) (fun j => 100-89*corr v i j) = 100-89*G.localX v i := by
  unfold Graph.localX
  rw [mean_sub, mean_const (G.row i), mean_mul]

lemma tiltShare_nonneg (hv : ∀ i, ‖v i‖ = 1) (i j : V) :
    0 ≤ tiltShare (corr v i j) (G.localX v i) (G.localX v j) (G.q i j) (G.q j i) := by
  have hd (k : V) : 0 ≤ 100-89*G.localX v k := by
    rw [← tilt_mean]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (G.q0 _ _) (tiltWeight_pos hv k l).le
  have ht := (tiltWeight_pos hv i j).le
  exact le_min (div_nonneg (mul_nonneg (G.q0 i j) ht) (hd i))
    (div_nonneg (mul_nonneg (G.q0 j i) ht) (hd j))

end QuantumXY.Refined
end
end

section
-- QuantumXY.TiltBound
/-! Round down both endpoint shares using the primal row tolerance. -/
namespace QuantumXY.Refined.Cert

private lemma shareLo_le {i j u : ℕ} {t y a q : ℝ}
    (ht : 1+t ≤ val i) (hy : val j ≤ y) (hu : val u ≤ q)
    (ha : y-1/100000 ≤ a) (hi : i ≤ 2*U) (hj : j ≤ U) (ha1 : a ≤ 1) :
    val (shareLo i j u) ≤ q*(100-89*t)/(100-89*a) := by
  have xeq : val (189*U-89*i) = 189-89*val i := by
    rw [val_eq, Nat.cast_sub (show 89*i ≤ 189*U by omega), val_eq]
    norm_num [U]
    ring
  have yeq : val (100*U+890-89*j) = 100+89/100000-89*val j := by
    rw [val_eq, Nat.cast_sub (show 89*j ≤ 100*U+890 by omega), val_eq]
    norm_num [U]
    ring
  have hx : val (189*U-89*i) ≤ 100-89*t := by linarith only [ht, xeq]
  have hd : 100-89*a ≤ val (100*U+890-89*j) := by linarith only [hy, ha, yeq]
  refine (le_div_iff₀ (by linarith only [ha1] : 0 < 100-89*a)).mpr ?_
  refine (mul_le_mul_of_nonneg_left hd (val_nonneg _)).trans (le_trans ?_
    (mul_le_mul hu hx (val_nonneg _) ((val_nonneg _).trans hu)))
  have h := (Nat.cast_le (α := ℝ)).mpr (Nat.div_mul_le_self ((189*U-89*i)*u) (100*U+890-89*j))
  simp only [shareLo, val_eq, Nat.mul_eq, Nat.add_eq, Nat.sub_eq, div_eq]
  rw [Nat.cast_mul, Nat.cast_mul] at h
  linarith only [h]

theorem tiltLo_le {i j k u w : ℕ} {t y v a b q r : ℝ}
    (ht : 1+t ≤ val i) (hy : val j ≤ y) (hv : val k ≤ v) (hu : val u ≤ q) (hw : val w ≤ r)
    (ha : y-1/100000 ≤ a) (hb : v-1/100000 ≤ b)
    (hi : i ≤ 2*U) (hj : j ≤ U) (hk : k ≤ U) (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    val (tiltLo i j k u w) ≤ tiltShare t a b q r :=
  le_min ((val_mono (min_le_left _ _)).trans (shareLo_le ht hy hu ha hi hj ha1))
    ((val_mono (min_le_right _ _)).trans (shareLo_le ht hv hw hb hi hk hb1))

variable {V R : Type*} [Fintype V] [NormedAddCommGroup R] [InnerProductSpace ℝ R]
  (G : Graph V) {v : V → R}

lemma tilt_row_lower (y : V → ℝ) (hv : ∀ i, ‖v i‖ = 1) (i : V) :
    y i-G.err y v i ≤ G.localX v i := by
  have hh := abs_real_inner_le_norm (v i) (G.action y v i)
  rw [hv, one_mul, abs_le] at hh
  have h := hh.2
  unfold Graph.action at h
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, G.inner_nbr] at h
  unfold Graph.err Graph.action
  linarith only [h]

end QuantumXY.Refined.Cert
end

section
-- QuantumXY.TripletTest
/-! State-independent edge comparison for the triplet projection. -/
noncomputable section
namespace QuantumXY.Refined

def Project (y q x z V : ℝ) : Prop :=
  ∀ κ l : ℝ, 0 ≤ l → l < 1 →
    2*κ*(center y*z-q*x)-κ^2 + l*(q+center y-κ)^2*((1+z-2*x)/4)
      - l/(1-l)*((1-q)^2/2)*((1-z)/2) ≤ V

def pot (t a b q r σ z : ℝ) : ℝ :=
  J*(θ*excess signedMoment t + (1-ρ)*tiltShare t a b q r*((1+z)/2)*σ)

/-- The row estimates a,b are the computed primal row means. -/
def Clears (t y v q r : ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ 1 → b ≤ 1 → y-1/100000 ≤ a → v-1/100000 ≤ b →
    ∀ x z V W : ℝ, 0 ≤ z → z ≤ 1 → 2*x ≤ 1+z → Project y q x z V → Project v r x z W →
    (price y q + price v r - 4*c0 - credit y - credit v)*z ≤
      scale y*V + scale v*W + (credit y + credit v)*(1-z) +
      pot t a b q r (score t q r y v) z + S (score t q r y v)*singlet x z

end QuantumXY.Refined
end
end

section
-- QuantumXY.ScoreTransfer
/-! Transfer dual scores to the matching actually computed from the primal
vectors. Every vertex pays a residual fee at most once in the matching. -/
noncomputable section
namespace QuantumXY.Refined
variable {V R : Type*} [Fintype V] [NormedAddCommGroup R] [InnerProductSpace ℝ R]
  (G : Graph V) (y : V → ℝ) (v : V → R)

def dualScore (i j : V) :=
  score (corr v i j) (G.q i j) (G.q j i) (y i) (y j)

lemma dualScore_symm (i j : V) : dualScore G y v i j = dualScore G y v j i := by
  unfold dualScore score
  congr 1
  funext k
  unfold bid corr
  rw [real_inner_comm (v i), add_comm (charge (lossK k) (y i) / G.q i j)]

private lemma cost_shift (hv : ∀ i, ‖v i‖ = 1) (k : Fin 270) (i j : V) :
    charge (lossK k) (G.localX v i)/G.q i j - charge (lossK k) (y i)/G.q i j ≤
      δ * (G.err y v i/G.q i j) := by
  have he : 0 ≤ G.err y v i := norm_nonneg _
  obtain ⟨hl0, hlu⟩ := lossK_bounds k
  have hc : unitCost (lossK k) (G.localX v i) - unitCost (lossK k) (y i) ≤ G.err y v i := by
    have hdiff : unitCost (lossK k) (G.localX v i) - unitCost (lossK k) (y i) =
        (α - lossK k / 4) * (G.localX v i - y i) := by
      unfold unitCost; ring
    rw [hdiff]
    have hrow : G.localX v i - y i ≤ G.err y v i := by linarith only [G.row_le y hv i]
    have hslope : 0 ≤ α - lossK k / 4 ∧ α - lossK k / 4 ≤ 1 := by
      unfold δ at hlu
      unfold α
      constructor <;> linarith
    exact (mul_le_mul_of_nonneg_left hrow hslope.1).trans (mul_le_of_le_one_left he hslope.2)
  have hchg : charge (lossK k) (G.localX v i) - charge (lossK k) (y i) ≤ δ * G.err y v i := by
    unfold charge
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left hc hl0).trans (mul_le_mul_of_nonneg_right hlu he)
  rw [← sub_div, mul_div_assoc']
  exact div_le_div_of_nonneg_right hchg (G.q0 i j)

private lemma score_shift (hv : ∀ i, ‖v i‖ = 1) (i j : V) :
    dualScore G y v i j ≤ Matching.net G v i j +
      δ * (G.err y v i/G.q i j + G.err y v j/G.q j i) := by
  unfold dualScore score
  apply Finset.sup'_le
  intro k _
  have hk : bid k (corr v i j) (G.q i j) (G.q j i) (G.localX v i) (G.localX v j) ≤
      Matching.net G v i j := bid_le _ _ _ _ _ _
  unfold bid at hk ⊢
  linarith only [hk,cost_shift G y v hv k i j,cost_shift G y v hv k j i]

/-- Comparison with an arbitrary matching evaluated at the dual scores. -/
theorem score_transfer (b d : Matching G) (loopless : ∀ i, G.q i i = 0)
    (hv : ∀ i, ‖v i‖ = 1)
    (best : ∀ a : Matching G, a.profit (Matching.net G v) ≤ b.profit (Matching.net G v)) :
    d.profit (dualScore G y v) ≤ b.profit (Matching.net G v) + 2*δ*mean G.μ (G.err y v) := by
  let fee := fun i j ↦ d.flag i j * (G.err y v i/G.q i j)
  have he : G.arc fee ≤ mean G.μ (G.err y v) := by
    refine mean_mono G.μ0 fun i ↦ ?_
    have hi : mean (G.q i) (fee i) = d.degree i * G.err y v i := by
      unfold mean fee Matching.degree
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : G.q i j = 0
      · simp [d.supported i j h]
      field_simp
    rw [hi]
    exact mul_le_of_le_one_left (norm_nonneg _) (d.degree_le loopless i)
  have hs (i j : V) : d.flag i j * dualScore G y v i j ≤
      d.flag i j * Matching.net G v i j + δ * (fee i j + fee j i) := by
    unfold fee
    rw [← d.symm i j]
    linarith only [mul_le_mul_of_nonneg_left (score_shift G y v hv i j) (d.nonneg i j)]
  have h := G.arc_mono hs
  rw [Graph.arc_add,Graph.arc_mul,Graph.arc_add,G.swap fee,
    ← d.profit_eq (dualScore_symm G y v),← d.profit_eq (Matching.net_symm G v)] at h
  linarith only [h,best d,mul_le_mul_of_nonneg_left he (by norm_num [δ] : 0 ≤ δ)]

end QuantumXY.Refined
end
end

section
-- QuantumXY.TripletBudget
/-! The vertex square gives a credit on each incident edge. We split
the mass-matching budget between the full-modulus spectral inequality
and the positive singlet excess, retaining the latter in the edge test. -/
noncomputable section
namespace QuantumXY.Refined

def Uniform : Prop :=
  ∀ t y v q r : ℝ, -1 ≤ t → t ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ v → v ≤ 1 →
    0 ≤ q → 0 ≤ r → q*r ≤ y*v → 2*q ≤ 1+y → 2*r ≤ 1+v →
    2*q*(1-y*t) ≤ 1-y^2 + 4/100000 → 2*r*(1-v*t) ≤ 1-v^2 + 4/100000 →
    Clears t y v q r

/-- The two row means and the variance bounds reverse with the edge. -/
theorem Clears.symm {t y v q r : ℝ} (h : Clears t y v q r) : Clears t v y r q := by
  intro b a hb ha hb' ha' x z W V hz hz' hx hw hv
  have hs : score t r q v y = score t q r y v := by
    unfold score
    congr 1
    funext k
    unfold bid
    rw [add_comm (charge (lossK k) v / r)]
  have ht : tiltShare t b a r q = tiltShare t a b q r := by
    unfold tiltShare
    rw [min_comm]
  have he := h a b ha hb ha' hb' x z V W hz hz' hx hv hw
  unfold pot at he ⊢
  rw [hs, ht]
  linarith only [he]

private lemma triangle_slack {y q t e : ℝ} (h : EndPoint y q t e) (he : e ≤ 1/100000) :
    2*q*(1-y*t) ≤ 1-y^2 + 4/100000 := by
  linarith only [h.triangle, mul_le_mul_of_nonneg_right h.e2 h.e0, mul_nonneg h.q0 h.e0, he]

private lemma price_bound {y q t e : ℝ} (h : EndPoint y q t e) : price y q ≤ 2 := by
  have hy := h.y0
  have hq : q ≤ 1 := by linarith only [h.cap,h.y1]
  unfold price L
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hq, hy]

/-- Keep the entire shifted variance before projecting onto a triplet. -/
def reserve (y s b T : ℝ) : ℝ := (2*b+2*T-4*s^2)/4+(s-center y)^2

/-- With constant scale numerator, the shifted variance and credit
use the entire quadratic remainder. -/
private lemma reserve_vertex {y s b T : ℝ} (hy : 0 ≤ y) :
    γ*(1+2*s) + (scale y*reserve y s b T + credit y)/2 =
      (1-c)*α*(1+y) + (c-c0) + 2*c0*s + L*residual y s b - L*(y-s) + L/(1+y)*T := by
  have hp : 0 < 1+y := by linarith
  have hl : 0 < L := by norm_num [L]
  unfold reserve scale residual center credit B P
  field_simp
  ring

/-- Nonpositive ZZ correlations need no certificate. For a large primal
residual, charge the two endpoint prices to the error budget instead. -/
private lemma local_gain (cert : Uniform) {t y v q r e d a b x z A B : ℝ}
    (ht : -1 ≤ t) (ht' : t ≤ 1) (hy : EndPoint y q t e) (hv : EndPoint v r t d)
    (hm : q*r ≤ y*v) (ha : a ≤ 1) (hb : b ≤ 1) (ha' : y-e ≤ a) (hb' : v-d ≤ b)
    (htr : 0 ≤ tiltShare t a b q r) (hz0 : -1 ≤ z) (hz : z ≤ 1) (hx : 2*x ≤ 1+z)
    (hA : Project y q x z A) (hB : Project v r x z B) :
    (price y q + price v r)*z - scale y*A - scale v*B - credit y - credit v ≤
      4*c0*|z| +
      pot t a b q r (score t q r y v) z + S (score t q r y v)*singlet x z + 400000*(e+d) := by
  have hsc := score_nonneg t q r y v
  have hp : 0 ≤ pot t a b q r (score t q r y v) z := by
    have hx' := excess_nonneg signed_phase ht ht'
    have hz' : 0 ≤ 1+z := by linarith only [hz0]
    exact mul_nonneg (by norm_num [J,c]) (add_nonneg
      (mul_nonneg (by norm_num [θ,δ]) hx')
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num [ρ]) htr)
        (div_nonneg hz' (by norm_num))) hsc))
  have hs : 0 ≤ S (score t q r y v)*singlet x z := by
    exact mul_nonneg (add_nonneg (mul_nonneg (by norm_num [J,c,ρ]) hsc)
      (by norm_num [c,c0])) (singlet_bounds hx).1
  have hν {l p s : ℝ} (hl : 0 ≤ l) (h : Project l p x z s) : 0 ≤ scale l*s := by
    apply mul_nonneg (scale_pos hl).le
    simpa using h 0 0 le_rfl zero_lt_one
  have hq0 := hy.q0
  have hr0 := hv.q0
  have hy0 := hy.y0
  have hv0 := hv.y0
  have hcy := credit_nonneg hy0
  have hcv := credit_nonneg hv0
  have he : 0 ≤ 400000*(e+d) := mul_nonneg (by norm_num) (add_nonneg hy.e0 hv.e0)
  have hc : 0 ≤ 4*c0*|z| := mul_nonneg (by norm_num [c0]) (abs_nonneg z)
  rcases le_total z 0 with hz' | hz'
  · have hpr : 0 ≤ price y q + price v r := by
      have hprice {u l : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ l) : 0 ≤ price u l :=
        mul_nonneg (div_nonneg (by norm_num [L]) (add_nonneg zero_le_one hu)) hl
      exact add_nonneg (hprice hy0 hq0) (hprice hv0 hr0)
    linarith only [hν hy.y0 hA, hν hv.y0 hB, hcy, hcv, hp, hs, he, hc,
      mul_nonpos_of_nonneg_of_nonpos hpr hz']
  rw [abs_of_nonneg hz'] at hc ⊢
  rcases le_total (e+d) (1/100000) with h | h
  · have hc := cert t y v q r ht ht' hy.y0 hy.y1 hv.y0 hv.y1 hy.q0 hv.q0 hm
      (by linarith only [hy.cap]) (by linarith only [hv.cap])
      (triangle_slack hy (by linarith only [h,hv.e0]))
      (triangle_slack hv (by linarith only [h,hy.e0]))
    have hl := hc a b ha hb (by linarith only [ha', h, hv.e0]) (by linarith only [hb', h, hy.e0])
      x z A B hz' hz hx hA hB
    linarith only [hl, he]
  linarith only [hν hy.y0 hA, hν hv.y0 hB, hcy, hcv, hp, hs, h, hc, hz,
    mul_le_mul_of_nonneg_right (add_le_add (price_bound hy) (price_bound hv)) hz']

variable {V H R : Type*} [Fintype V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup R] [InnerProductSpace ℝ R] (G : Graph V)

def starReserve (y : V → ℝ) (g : V → R) (z : V → V → ℝ) (i : V) : ℝ :=
  reserve (y i) (G.localX g i) (G.localB g i) (G.localT z i)

private def ledger (y : V → ℝ) (g : V → R) (z : V → V → ℝ) (i j : V) : ℝ :=
  price (y i) (G.q i j)*z i j-scale (y i)*starReserve G y g z i-credit (y i)

private def tiltedCash (v : V → R) (z σ : V → V → ℝ) (i j : V) : ℝ :=
  pot (corr v i j) (G.localX v i) (G.localX v j) (G.q i j) (G.q j i) (σ i j) (z i j)

variable {G} {g v w : V → R} {m M ε : ℝ} {y : V → ℝ} {z : V → V → ℝ}

private lemma triplet_vertices (spin : G.Spin g z m) (D : G.Dual y w) :
    γ*(1+2*G.arc (corr g)) ≤ (1-c)*α*(1+mean G.μ y) + (c-c0) + 2*c0*G.arc (corr g) +
      (1/2)*G.arc (ledger G y g z) := by
  have one (i : V) :
      γ*(1+2*G.localX g i) ≤ (1-c)*α*(1+y i) + (c-c0) + 2*c0*G.localX g i +
        L*residual (y i) (G.localX g i) (G.localB g i) - L*(y i-G.localX g i) +
        (1/2)*mean (G.q i) (ledger G y g z i) := by
    have hb : mean (G.q i) (ledger G y g z i) =
        (2*(L/(1+y i)))*G.localT z i - scale (y i)*starReserve G y g z i - credit (y i) := by
      unfold ledger price Graph.localT
      rw [← mul_div_assoc]
      simp only [mul_assoc, mean_sub, mean_mul, mean_const (G.row i)]
    rw [hb]
    unfold starReserve
    linarith only [reserve_vertex (s := G.localX g i) (b := G.localB g i)
      (T := G.localT z i) (D.nonneg i)]
  have h := mean_mono G.μ0 one
  simp only [mean_add, mean_sub, mean_mul, mean_const G.total] at h
  have ht := G.trace_bound D.nonneg D.psd spin.unit
  have hx : mean G.μ (G.localX g) = G.arc (corr g) := rfl
  rw [hx] at h
  change _ ≤ _ + (1/2)*mean G.μ (fun i => mean (G.q i) (ledger G y g z i))
  linarith only [h, mul_le_mul_of_nonneg_left ht (by norm_num [L] : 0 ≤ L)]

private lemma triplet_edges (cert : Uniform) (loopless : ∀ i, G.q i i = 0)
    (spin : G.Spin g z m) (hz : ∀ i j, -1 ≤ z i j) (D : G.Dual y w) (hv : ∀ i, ‖v i‖ = 1)
    (hp : ∀ i j, i ≠ j →
      Project (y i) (G.q i j) (corr g i j) (z i j) (starReserve G y g z i)) :
    2*G.arc (ledger G y g z) ≤
      4*c0*G.arc (fun i j => |z i j|) +
      G.arc (tiltedCash G v z (dualScore G y v)) +
      G.arc (fun i j => S (dualScore G y v i j)*singlet (corr g i j) (z i j)) +
      800000*mean G.μ (G.err y v) := by
  have ha (i : V) : G.localX v i ≤ 1 := by
    have h := mean_mono (G.q0 i) (f := corr v i) (g := fun _ => 1)
      (fun j => (corr_bounds hv i j).2)
    rw [mean_const (G.row i)] at h
    exact h
  have h : G.arc (fun i j => ledger G y g z i j + ledger G y g z j i) ≤
      G.arc (fun i j => 4*c0*|z i j| +
        tiltedCash G v z (dualScore G y v) i j +
        S (dualScore G y v i j)*singlet (corr g i j) (z i j) +
        400000*(G.err y v i + G.err y v j)) := by
    rw [arc_sum, arc_sum]
    refine Finset.sum_le_sum ?_
    rintro ⟨i,j⟩ _
    by_cases hij : i = j
    · subst j
      simp [weight, loopless]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg G (i,j))
    have ht : corr v j i = corr v i j := by unfold corr; rw [real_inner_comm]
    have hx : corr g j i = corr g i j := by unfold corr; rw [real_inner_comm]
    have hrev := D.endpoint hv j i
    have hproj := hp j i (Ne.symm hij)
    rw [ht] at hrev
    rw [hx, spin.symm j i] at hproj
    have he := local_gain cert (corr_bounds hv i j).1 (corr_bounds hv i j).2
      (D.endpoint hv i j) hrev (D.minor i j) (ha i) (ha j)
      (Cert.tilt_row_lower G y hv i) (Cert.tilt_row_lower G y hv j)
      (tiltShare_nonneg G hv i j) (hz i j) (spin.upper i j) (spin.bell i j) (hp i j hij) hproj
    dsimp only [ledger, tiltedCash, dualScore]
    rw [spin.symm j i]
    linarith only [he]
  simp only [Graph.arc_add, Graph.arc_mul, G.swap (ledger G y g z),
    G.left (G.err y v), G.right (G.err y v)] at h
  linarith only [h]

/-- The selected subgraph in the mass bound pays for the positive singlet
excess before any Bell relaxation. -/
theorem singlet_mass (spin : G.Spin g z m) :
    G.arc (fun i j => singlet (corr g i j) (z i j)) ≤ m := by
  let keep := fun i j => if 0 < 2*corr g i j + z i j - 1 then (1 : ℝ) else 0
  have h := spin.spectral keep (by
    intro i j
    unfold keep corr
    rw [real_inner_comm (g j) (g i), spin.symm i j]) (by
    intro i j
    unfold keep
    split <;> simp)
  have he (i j : V) : keep i j * (2*corr g i j + z i j - 1) =
      2 * singlet (corr g i j) (z i j) := by
    unfold keep singlet
    split
    · rename_i hpos
      rw [max_eq_right (by linarith : 0 ≤ (2*corr g i j + z i j - 1)/2)]
      ring
    · rename_i hneg
      rw [max_eq_left (by linarith : (2*corr g i j + z i j - 1)/2 ≤ 0)]
      ring
  simp only [he, Graph.arc_mul] at h
  exact le_of_mul_le_mul_left h (by norm_num : (0 : ℝ) < 2)

/-- Both matching certificates transfer to a single maximum-score matching.
The tolerance loss includes the contribution of every large-error endpoint. -/
theorem triplet_gain_bound (cert : Uniform) (P : Pauli V H) {ψ : H}
    (hψ : ‖ψ‖ = 1) (loopless : ∀ i, G.q i i = 0)
    (spin : G.Spin g (P.z ψ) m) (D : G.Dual y w)
    (hv : ∀ i, ‖v i‖ = 1) (hgap : mean G.μ y - G.arc (corr v) ≤ ε)
    (hp : ∀ i j, i ≠ j →
      Project (y i) (G.q i j) (corr g i j) (P.z ψ i j) (starReserve G y g (P.z ψ) i))
    (hcut : G.arc (fun i j => tiltShare (corr v i j) (G.localX v i) (G.localX v j)
      (G.q i j) (G.q j i)*((1+P.z ψ i j)/2)*dualScore G y v i j) ≤ M)
    (hsing : G.arc (fun i j => dualScore G y v i j*singlet (corr g i j) (P.z ψ i j)) ≤ M) :
    γ*G.energy g ≤ lower G v m M + (1-c)*α*ε + 200000*mean G.μ (G.err y v) := by
  have hver := triplet_vertices spin D
  have hz (i j : V) : -1 ≤ P.z ψ i j := by
    have h := (le_abs_self _).trans (abs_real_inner_le_norm (P.J i ψ) (P.J j ψ))
    rw [P.normJ, P.normJ, hψ, one_mul] at h
    exact neg_le_neg h
  have hedge := triplet_edges cert loopless spin hz D hv hp
  have hm := spin.matching_abs
  have hmass := singlet_mass spin
  have he : G.arc (tiltedCash G v (P.z ψ) (dualScore G y v)) =
      J*(θ*G.arc (fun i j => excess signedMoment (corr v i j)) +
      (1-ρ)*G.arc (fun i j => tiltShare (corr v i j) (G.localX v i) (G.localX v j)
        (G.q i j) (G.q j i)*((1+P.z ψ i j)/2)*dualScore G y v i j)) := by
    unfold tiltedCash pot
    simp only [mul_assoc, Graph.arc_mul, Graph.arc_add]
  have hs : G.arc (fun i j => S (dualScore G y v i j)*singlet (corr g i j) (P.z ψ i j)) =
      (J*ρ)*G.arc (fun i j => dualScore G y v i j*singlet (corr g i j) (P.z ψ i j)) +
      8*(c-c0)*G.arc (fun i j => singlet (corr g i j) (P.z ψ i j)) := by
    simp only [S, add_mul, mul_assoc, Graph.arc_mul, Graph.arc_add]
  rw [he, hs] at hedge
  unfold J ρ c c0 at hedge
  unfold c c0 α at hver
  unfold lower Graph.energy c α
  linarith only [hver, hedge, hm, hmass, hgap, hcut, hsing]

end QuantumXY.Refined
end
end

section
-- QuantumXY.CutPacking
/-! A cut turns a symmetric fractional matching into an ordinary matching
of at least its crossing profit. The cut supplied by the commuting relative
Z observables crosses edge ij with probability (1 + zᵢⱼ)/2. -/
noncomputable section
namespace QuantumXY
namespace Refined

variable {V : Type*} [Fintype V] (G : Graph V)

/-- Each endpoint normalizes its own tilted weights. Taking the smaller
offer gives a symmetric matrix with row sums at most one. -/
def cutRate (w : V → V → ℝ) (i j : V) :=
  min (G.q i j * w i j / mean (G.q i) (w i))
      (G.q j i * w j i / mean (G.q j) (w j))

lemma cutRate_nonneg (w : V → V → ℝ) (hw : ∀ i j, 0 < w i j) (i j : V) :
    0 ≤ cutRate G w i j := by
  have hn (a b : V) := mul_nonneg (G.q0 a b) (hw a b).le
  have hm (a : V) : 0 ≤ mean (G.q a) (w a) := Finset.sum_nonneg fun b _ => hn a b
  exact le_min (div_nonneg (hn i j) (hm i)) (div_nonneg (hn j i) (hm j))

private lemma rate_row (w : V → V → ℝ) (i : V) :
    ∑ j, cutRate G w i j ≤ 1 := by
  calc
    _ ≤ ∑ j, G.q i j * w i j / mean (G.q i) (w i) :=
      Finset.sum_le_sum fun _ _ => min_le_left _ _
    _ ≤ 1 := by
      rw [← Finset.sum_div]
      change mean (G.q i) (w i) / mean (G.q i) (w i) ≤ 1
      by_cases h : mean (G.q i) (w i) = 0 <;> simp [h]

private lemma perm_average [DecidableEq V] (M : Matrix V V ℝ)
    (hM : M ∈ doublyStochastic ℝ V) (F : V × V → ℝ) (B : ℝ)
    (h : ∀ π : Equiv.Perm V, ∑ e : V × V, π.permMatrix ℝ e.1 e.2 * F e ≤ B) :
    ∑ e : V × V, M e.1 e.2 * F e ≤ B := by
  obtain ⟨a,ha,hs,he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have rew (i j : V) : M i j = ∑ π, a π * π.permMatrix ℝ i j := by
    rw [← he]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [rew, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ π : Equiv.Perm V, a π * ∑ e : V × V, π.permMatrix ℝ e.1 e.2 * F e := by
      simp only [Finset.mul_sum,mul_assoc]
    _ ≤ ∑ π, a π * B :=
      Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (h π) (ha π)
    _ = B := by rw [← Finset.sum_mul,hs,one_mul]

private def side (s : V → Bool) (k : Bool) (e : V × V) : ℝ :=
  if s e.1 = k ∧ s e.2 ≠ k then 1 else 0

/-- For either orientation of a cut, the crossing arcs of a permutation
with positive weight give a matching. -/
private lemma one_side [DecidableEq V] (σ : V → V → ℝ) {d : Matching G}
    (best : ∀ b : Matching G, b.profit σ ≤ d.profit σ) (s : V → Bool)
    (π : Equiv.Perm V) (k : Bool) :
    ∑ e : V × V, π.permMatrix ℝ e.1 e.2 * (weight G e * side s k e * σ e.1 e.2)
      ≤ d.profit σ / 2 := by
  let C := (Finset.univ : Finset (V × V)).filter fun e =>
    π e.1 = e.2 ∧ s e.1 = k ∧ s e.2 ≠ k ∧ 0 < weight G e
  have dis : ∀ e ∈ C, ∀ f ∈ C, touch e f → e = f := by
    rintro ⟨i,j⟩ he ⟨l,m⟩ hf ht
    obtain ⟨hij,hi,hj,_⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨hlm,hl,hm,_⟩ := (Finset.mem_filter.mp hf).2
    change l = i ∨ l = j ∨ m = i ∨ m = j at ht
    have hinj := π.injective
    unfold Function.Injective at hinj
    grind
  let b : Matching G := ⟨C,fun _ h => (Finset.mem_filter.mp h).2.2.2.2,dis⟩
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply le_trans _ (best b)
  apply le_of_eq
  rw [Finset.sum_mul]
  change _ = ∑ e ∈ C, 2 * weight G e * σ e.1 e.2
  unfold C
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i,j⟩ _
  by_cases hw : 0 < weight G (i,j)
  · simp [side, Equiv.toPEquiv_apply,hw]
    split_ifs <;> first | ring1 | grind
  · have hh := le_antisymm (not_lt.mp hw) (weight_nonneg G (i,j))
    simp [hh]

private def cut (s : V → Bool) (i j : V) : ℝ := if s i = s j then 0 else 1

private lemma sign_cut (w : V → V → ℝ) (hw : ∀ i j, 0 < w i j)
    (σ : V → V → ℝ) {d : Matching G}
    (best : ∀ b : Matching G, b.profit σ ≤ d.profit σ) (s : V → Bool) :
    G.arc (fun i j => cutRate G w i j * σ i j * cut s i j) ≤ d.profit σ := by
  classical
  let M := Matrix.of fun i j => cutRate G w i j +
    if i = j then 1 - ∑ l, cutRate G w i l else 0
  have sym (i j : V) : M i j = M j i := by
    by_cases h : i = j
    · rw [h]
    simp [M,cutRate,h,Ne.symm h,min_comm]
  have row (i : V) : ∑ j, M i j = 1 := by
    simp [M, Finset.sum_add_distrib]
  have hM : M ∈ doublyStochastic ℝ V := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨?_,row,?_⟩
    · intro i j
      simp only [M,Matrix.of_apply]
      refine add_nonneg (cutRate_nonneg G w hw i j) ?_
      split
      · exact sub_nonneg.mpr (rate_row G w i)
      · exact le_rfl
    · intro j
      simp only [fun i => sym i j, row]
  let F (e : V × V) := weight G e * cut s e.1 e.2 * σ e.1 e.2
  rw [arc_sum]
  have he : ∀ e : V × V, weight G e * (cutRate G w e.1 e.2 * σ e.1 e.2 * cut s e.1 e.2)
      = M e.1 e.2 * F e := by
    rintro ⟨i,j⟩
    by_cases h : i = j
    · simp [F,cut,h]
    simp [F,M,h]
    ring
  simp only [he]
  refine perm_average M hM F _ ?_
  intro π
  have hc (i j : V) : cut s i j = side s true (i,j) + side s false (i,j) := by
    cases hi : s i <;> cases hj : s j <;> simp [cut,side,hi,hj]
  simp only [F,hc,mul_add,add_mul,Finset.sum_add_distrib]
  linarith only [one_side G σ best s π true, one_side G σ best s π false]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Iteratively split along the eigenvalues ±1. The proof uses unnormalized
vectors, so zero branches require no special convention. -/
private lemma lift_cut (T : V → H →ₗ[ℝ] H)
    (sq : ∀ i φ, T i (T i φ) = φ)
    (comm : ∀ i j φ, T i (T j φ) = T j (T i φ))
    (iso : ∀ i φ χ, inner ℝ (T i φ) (T i χ) = inner ℝ φ χ)
    (F : V → V → ℝ) (B : ℝ)
    (hcut : ∀ s, G.arc (fun i j => F i j * cut s i j) ≤ B) (ψ : H) :
    G.arc (fun i j => F i j * ((‖ψ‖^2 - inner ℝ (T i ψ) (T j ψ))/2)) ≤ B * ‖ψ‖^2 := by
  classical
  let cost := fun φ : H =>
    G.arc (fun i j => F i j * ((‖φ‖^2 - inner ℝ (T i φ) (T j φ))/2))
  have norm (i : V) (φ : H) : ‖T i φ‖^2 = ‖φ‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using iso i φ φ
  have go (s : Finset V) (φ : H) (hφ : ∀ i, i ∉ s → T i φ = φ ∨ T i φ = -φ) :
      cost φ ≤ B * ‖φ‖^2 := by
    induction s using Finset.induction_on generalizing φ with
    | empty =>
      let sign := fun i => decide (T i φ = φ)
      have eq : cost φ = ‖φ‖^2 * G.arc (fun i j => F i j * cut sign i j) := by
        rw [← Graph.arc_mul]
        apply congrArg G.arc
        funext i j
        have pos (k : V) (hk : sign k = true) : T k φ = φ := of_decide_eq_true hk
        have neg (k : V) (hk : sign k = false) : T k φ = -φ :=
          (hφ k (by simp)).resolve_left (of_decide_eq_false hk)
        cases hi : sign i <;> cases hj : sign j
        · simp [cut,hi,hj,neg i hi,neg j hj]
        · simp [cut,hi,hj,neg i hi,pos j hj]
          ring
        · simp [cut,hi,hj,pos i hi,neg j hj]
          ring
        · simp [cut,hi,hj,pos i hi,pos j hj]
      rw [eq,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hcut sign) (sq_nonneg _)
    | @insert i s hi ih =>
      have hp := ih (φ + T i φ) (by
        intro j hj
        by_cases hji : j = i
        · subst j
          left
          rw [map_add,sq,add_comm]
        rw [map_add,comm j i]
        rcases hφ j (by simp [hj,hji]) with h|h
        · left
          rw [h]
        right
        rw [h,map_neg]
        abel)
      have hm := ih (φ - T i φ) (by
        intro j hj
        by_cases hji : j = i
        · subst j
          right
          rw [map_sub,sq,neg_sub]
        rw [map_sub,comm j i]
        rcases hφ j (by simp [hj,hji]) with h|h
        · left
          rw [h]
        right
        rw [h,map_neg]
        abel)
      have he : cost (φ + T i φ) + cost (φ - T i φ) = 4 * cost φ := by
        unfold cost
        rw [← Graph.arc_add,← Graph.arc_mul]
        apply congrArg G.arc
        funext j k
        rw [map_add,map_add,map_sub,map_sub,comm j i,comm k i]
        simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_add_right,
          inner_sub_left,inner_sub_right,iso,norm]
        ring
      have hn : ‖φ + T i φ‖^2 + ‖φ - T i φ‖^2 = 4 * ‖φ‖^2 := by
        rw [norm_add_sq_real,norm_sub_sq_real,norm]
        ring
      linarith only [he,hp,hm,congrArg (B * ·) hn]
  exact go Finset.univ ψ (by simp)
end Refined

namespace Pauli
open Refined
variable {V H : Type*} [Fintype V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- At each vertex use the involution Jₒ Jᵢ relative to a fixed vertex o.
The extra Jₒ cancels in every inner product. The optimizer of the original
matching objective pays for all crossing profits, including this average. -/
theorem cut_pack (P : Pauli V H) (G : Graph V) {ψ : H} (hψ : ‖ψ‖ = 1)
    (w : V → V → ℝ) (hw : ∀ i j, 0 < w i j) (σ : V → V → ℝ) {d : Matching G}
    (best : ∀ b : Matching G, b.profit σ ≤ d.profit σ) :
    G.arc (fun i j => cutRate G w i j * ((1 + P.z ψ i j)/2) * σ i j) ≤ d.profit σ := by
  obtain ⟨o⟩ : Nonempty V := by
    by_contra h
    let _ : IsEmpty V := not_nonempty_iff.mp h
    simpa using G.total
  let T (i : V) := ((P.X o).comp (P.Y o)).comp ((P.X i).comp (P.Y i))
  have jj (i j : V) (φ : H) : P.J i (P.J j φ) = P.J j (P.J i φ) := by
    by_cases hij : i = j
    · rw [hij]
    unfold Pauli.J
    rw [← P.xy (Ne.symm hij),P.xx hij,P.yy hij,P.xy hij]
  have square (i : V) (φ : H) : P.J i (P.J i φ) = -φ := by
    unfold Pauli.J
    rw [P.anti,P.sqY,map_neg,P.sqX]
  have prod (i j : V) (φ : H) : T i (T j φ) = -P.J i (P.J j φ) := by
    change P.J o (P.J i (P.J o (P.J j φ))) = _
    rw [jj i o,square]
  have sq (i : V) (φ : H) : T i (T i φ) = φ := by rw [prod,square,neg_neg]
  have comm (i j : V) (φ : H) : T i (T j φ) = T j (T i φ) := by rw [prod,prod,jj i j]
  have iso (i : V) (φ χ : H) : inner ℝ (T i φ) (T i χ) = inner ℝ φ χ :=
    (P.isoJ o (P.J i φ) (P.J i χ)).trans (P.isoJ i φ χ)
  have he (i j : V) : inner ℝ (T i ψ) (T j ψ) = inner ℝ (P.J i ψ) (P.J j ψ) :=
    P.isoJ o _ _
  have h := lift_cut G T sq comm iso (fun i j => cutRate G w i j * σ i j)
    (d.profit σ) (sign_cut G w hw σ best) ψ
  simp only [he,hψ,one_pow,mul_one] at h
  apply le_trans _ h
  apply G.arc_mono
  intro i j
  unfold z
  exact le_of_eq (by ring)
end Pauli
end QuantumXY
end
end

section
-- QuantumXY.TiltedCut
/-! Specialize the cut packing theorem to the planar correlations. -/
noncomputable section
namespace QuantumXY.Refined

variable {V H R : Type*} [Fintype V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup R] [InnerProductSpace ℝ R]

theorem tilted_pack (P : Pauli V H) (G : Graph V) {ψ : H} (hψ : ‖ψ‖ = 1)
    {v : V → R} (hv : ∀ i, ‖v i‖ = 1) (σ : V → V → ℝ) {d : Matching G}
    (best : ∀ b : Matching G, b.profit σ ≤ d.profit σ) :
    G.arc (fun i j => tiltShare (corr v i j) (G.localX v i) (G.localX v j)
      (G.q i j) (G.q j i) * ((1+P.z ψ i j)/2) * σ i j) ≤ d.profit σ := by
  have h := P.cut_pack G hψ (fun i j => 100-89*corr v i j) (tiltWeight_pos hv) σ best
  refine le_trans (le_of_eq ?_) h
  congr 1
  funext i j
  have hsym : corr v j i = corr v i j := by unfold corr; rw [real_inner_comm]
  unfold cutRate tiltShare
  rw [tilt_mean, tilt_mean]
  simp only [hsym]

end QuantumXY.Refined
end
end

section
-- QuantumXY.Covariance
/-! Covariance of the weighted XY star with the ZZ operator on one incident edge. -/
noncomputable section
namespace QuantumXY.Pauli
variable {V H R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup R] [InnerProductSpace ℝ R] (P : Pauli V H)
  {i j k : V} {ψ : H} {g : V → R}

private lemma JX (hij : i ≠ j) (a : H) :
    P.J i (P.X j a) = P.X j (P.J i a) := by
  unfold J
  rw [← P.xy hij.symm, P.xx hij]

private lemma JY (hij : i ≠ j) (a : H) :
    P.J i (P.Y j a) = P.Y j (P.J i a) := by
  unfold J
  rw [P.yy hij, P.xy hij]

private lemma twist (a : H) (hik : i ≠ k) :
    P.J i (P.pair a i k) = -P.pair (P.J i a) i k := by
  unfold pair
  rw [← P.JX hik, ← P.JY hik]
  unfold J
  simp only [map_add, P.anti, P.sqY, map_neg, P.sqX]
  abel

private lemma vanish (a : H) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    inner ℝ (P.J i (P.J j a)) (P.pair a i k) = 0 := by
  have hs : ∀ b : H, inner ℝ a (P.pair b i k) = inner ℝ (P.pair a i k) b := by
    intro b
    unfold pair
    rw [inner_add_right, inner_add_left, ← P.adjX, ← P.adjX, ← P.adjY, ← P.adjY,
      P.xx hik, P.yy hik]
  have h := P.skew i (P.J j a) (P.pair a i k)
  rw [P.twist a hik, inner_neg_right, neg_inj] at h
  have h' := P.skew j a (P.pair (P.J i a) i k)
  rw [show P.J j (P.pair (P.J i a) i k) = P.pair (P.J j (P.J i a)) i k by
      unfold pair J
      simp only [map_add]
      rw [← P.xy hij, ← P.xy hjk.symm, P.xx hij.symm, P.xx hjk, P.yy hij.symm,
        P.yy hjk, P.xy hij.symm, P.xy hjk], hs,
      show P.J j (P.J i a) = P.J i (P.J j a) by
        change P.J j (P.X i (P.Y i a)) = _
        rw [P.JX hij.symm, P.JY hij.symm]; rfl, real_inner_comm (P.J i (P.J j a))] at h'
  linarith only [h, h']

variable [Fintype V] (G : Graph V)

theorem star_overlap (hg : P.Gram ψ g) (loopless : ∀ i, G.q i i = 0) (hij : i ≠ j) :
    inner ℝ (P.J i (P.J j ψ)) (P.star G ψ i) = -2 * G.q i j * corr g i j := by
  classical
  unfold star
  rw [inner_sum, Finset.sum_eq_single j]
  · rw [real_inner_smul_right, show inner ℝ (P.J i (P.J j ψ)) (P.pair ψ i j) =
        -inner ℝ (P.J j ψ) (P.J i (P.pair ψ i j)) by rw [P.skew, neg_neg],
      P.pair_skew ψ hij, inner_neg_right, P.isoJ, P.expectation hg]
    ring
  · intro k _ hkj
    by_cases h : i = k
    · subst k
      simp [loopless]
    rw [real_inner_smul_right, P.vanish ψ hij h hkj.symm, mul_zero]
  · simp

end QuantumXY.Pauli
end
end

section
-- QuantumXY.Projected
/-! Two estimates for the projected star comparison. Subtracting a multiple of
the ZZ vector retains the covariance term in the norm of the recentered star.
Young's inequality then lets us pay for its projected remainder. -/

noncomputable section
namespace QuantumXY.Pauli
variable {V H R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup R] [InnerProductSpace ℝ R] (P : Pauli V H)
  {i j : V} {ψ : H} {g : V → R}

omit [InnerProductSpace ℝ H] in
lemma projected_reverse {A B : H} {l : ℝ} (hl : 0 ≤ l) (hl' : l < 1) :
    l*‖A‖^2 - l/(1-l)*‖B‖^2 ≤ ‖A+B‖^2 := by
  have h : ‖A‖ ≤ ‖A+B‖ + ‖B‖ := by simpa using norm_sub_le (A+B) B
  have hp := sub_pos.mpr hl'
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub, ← mul_assoc (1-l) _ (‖B‖^2), mul_div_cancel₀ _ hp.ne']
  linarith only [sq_nonneg ((1-l)*‖A+B‖-l*‖B‖),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (mul_nonneg hp.le hl)]

variable [Fintype V] (G : Graph V)

lemma recentered_sq (hψ : ‖ψ‖ = 1) (hg : P.Gram ψ g) (loopless : ∀ i, G.q i i = 0)
    (hij : i ≠ j) (m κ : ℝ) :
    ‖P.star G ψ i + (2*m) • ψ - (2*κ) • P.J i (P.J j ψ)‖^2 =
      2*G.localB g i + 2*G.localT (P.z ψ) i - 4*(G.localX g i)^2 +
      4*(G.localX g i-m)^2 - 8*κ*(m*P.z ψ i j-G.q i j*corr g i j)+4*κ^2 := by
  have hz : inner ℝ ψ (P.J i (P.J j ψ)) = P.z ψ i j := by
    rw [P.skew]
    rfl
  rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    hz, real_inner_comm ψ (P.star G ψ i), P.star_expectation G hg,
    real_inner_comm (P.J i (P.J j ψ)) (P.star G ψ i), P.star_overlap G hg loopless hij,
    P.star_sq G hψ hg loopless, norm_smul, norm_smul, P.normJ, P.normJ, hψ, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

end QuantumXY.Pauli
end
end

section
-- QuantumXY.StarRemainder
/-! Test a recentered star along the triplet with XX = YY = +1.
On another edge incident to the center, the XX and YY images of this
triplet are orthogonal. Both lie in the opposite ZZ sector. -/
noncomputable section
namespace QuantumXY.Pauli
variable {V H R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup R] [InnerProductSpace ℝ R] (P : Pauli V H)
  {i j k : V} {ψ : H} {g : V → R}

private def exx (i j : V) (x : H) := P.X i (P.X j x)
private def eyy (i j : V) (x : H) := P.Y i (P.Y j x)

private lemma exx_adj (hij : i ≠ j) (x y : H) :
    inner ℝ x (P.exx i j y) = inner ℝ (P.exx i j x) y := by
  unfold exx
  rw [← P.adjX, ← P.adjX, P.xx hij.symm]

private lemma eyy_adj (hij : i ≠ j) (x y : H) :
    inner ℝ x (P.eyy i j y) = inner ℝ (P.eyy i j x) y := by
  unfold eyy
  rw [← P.adjY, ← P.adjY, P.yy hij.symm]

private lemma exx_eyy (hij : i ≠ j) (x : H) :
    P.exx i j (P.eyy i j x) = P.J i (P.J j x) := by
  unfold exx eyy J
  rw [P.xy hij.symm]

private lemma eyy_exx (hij : i ≠ j) (x : H) :
    P.eyy i j (P.exx i j x) = P.J i (P.J j x) := by
  unfold exx eyy J
  rw [← P.xy hij, P.anti, P.anti, map_neg, map_neg, neg_neg]

private lemma exx_comm (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : H) :
    P.exx i j (P.exx i k x) = P.exx i k (P.exx i j x) := by
  unfold exx
  rw [P.xx hij.symm, P.sqX, P.xx hik.symm, P.sqX, P.xx hjk]

private lemma eyy_comm (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : H) :
    P.eyy i j (P.eyy i k x) = P.eyy i k (P.eyy i j x) := by
  unfold eyy
  rw [P.yy hij.symm, P.sqY, P.yy hik.symm, P.sqY, P.yy hjk]

private lemma exx_anti (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : H) :
    P.exx i j (P.eyy i k x) = -P.eyy i k (P.exx i j x) := by
  unfold exx eyy
  rw [P.xy hij.symm, P.xy hjk, ← P.xy hik, P.anti, neg_neg]

/-- Four times the projection onto the common +1 eigenspace. -/
private def tri (i j : V) (x : H) := x + P.J i (P.J j x) + P.pair x i j

private lemma tri_exx (hij : i ≠ j) (x : H) :
    P.exx i j (P.tri i j x) = P.tri i j x := by
  have he : P.tri i j x = (x + P.eyy i j x) + P.exx i j (x + P.eyy i j x) := by
    unfold tri
    rw [← P.exx_eyy hij]
    simp only [exx, eyy, pair, map_add]
    abel
  rw [he]
  generalize x + P.eyy i j x = b
  unfold exx
  rw [map_add, map_add, P.xx hij.symm, P.sqX, P.sqX, add_comm]

private lemma tri_eyy (hij : i ≠ j) (x : H) :
    P.eyy i j (P.tri i j x) = P.tri i j x := by
  have he : P.tri i j x = (x + P.exx i j x) + P.eyy i j (x + P.exx i j x) := by
    unfold tri
    rw [← P.eyy_exx hij]
    simp only [exx, eyy, pair, map_add]
    abel
  rw [he]
  generalize x + P.exx i j x = b
  unfold eyy
  rw [map_add, map_add, P.yy hij.symm, P.sqY, P.sqY, add_comm]

private lemma tri_inner (hij : i ≠ j) (x : H) :
    inner ℝ (P.tri i j ψ) (P.J i (P.J j x)) = inner ℝ (P.tri i j ψ) x := by
  rw [← P.exx_eyy hij, P.exx_adj hij, P.tri_exx hij, P.eyy_adj hij, P.tri_eyy hij]

private lemma tri_pair (hij : i ≠ j) (x : H) :
    inner ℝ (P.tri i j ψ) (P.pair x i j) = 2*inner ℝ (P.tri i j ψ) x := by
  change inner ℝ _ (P.exx i j x + P.eyy i j x) = _
  rw [inner_add_right, P.exx_adj hij, P.eyy_adj hij, P.tri_exx hij, P.tri_eyy hij, two_mul]

private lemma tri_sq (hij : i ≠ j) (x : H) :
    ‖P.tri i j x‖^2 = 4*inner ℝ (P.tri i j x) x := by
  rw [← real_inner_self_eq_norm_sq]
  conv => lhs; rhs; unfold tri
  rw [inner_add_right, inner_add_right, P.tri_inner hij, P.tri_pair hij]
  ring

private lemma tri_overlap (hψ : ‖ψ‖ = 1) (hg : P.Gram ψ g) :
    inner ℝ (P.tri i j ψ) ψ = 1 + P.z ψ i j - 2*corr g i j := by
  rw [real_inner_comm, tri, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, hψ, P.skew, P.expectation hg]
  unfold z
  ring

private lemma tri_mixed (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hψ : ‖ψ‖ = 1) :
    |inner ℝ (P.tri i j ψ) (P.pair ψ i k)| ≤ ‖P.tri i j ψ‖ * Real.sqrt (1-P.z ψ i j) := by
  let b := P.tri i j ψ
  let a := P.exx i k b
  let d := P.eyy i k b
  have ha : P.exx i j a = a := by
    unfold a b
    rw [P.exx_comm hij hik hjk, P.tri_exx hij]
  have ha' : P.eyy i j a = -a := by
    unfold a b
    rw [← neg_eq_iff_eq_neg, ← P.exx_anti hik hij hjk.symm, P.tri_eyy hij]
  have hd : P.exx i j d = -d := by
    unfold d b
    rw [P.exx_anti hij hik hjk, P.tri_exx hij]
  have hd' : P.eyy i j d = d := by
    unfold d b
    rw [P.eyy_comm hij hik hjk, P.tri_eyy hij]
  have hzero : inner ℝ a d = 0 := by
    have hh := P.exx_adj hij a d
    rw [ha, hd, inner_neg_right] at hh
    linarith only [hh]
  have hn : ‖a+d‖^2 = 2*‖b‖^2 := by
    rw [norm_add_sq_real, hzero, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    unfold a d exx eyy
    rw [P.isoX, P.isoX, P.isoY, P.isoY, real_inner_self_eq_norm_sq]
    ring
  have hsum : inner ℝ (a+d) (ψ-P.J i (P.J j ψ)) = 2*inner ℝ b (P.pair ψ i k) := by
    rw [inner_sub_right, inner_add_left, inner_add_left, ← P.exx_eyy hij, P.exx_adj hij,
      P.exx_adj hij d, ha, hd, inner_neg_left, P.eyy_adj hij, P.eyy_adj hij d, ha', hd',
      inner_neg_left]
    change _ = 2*inner ℝ b (P.exx i k ψ + P.eyy i k ψ)
    rw [inner_add_right, P.exx_adj hik, P.eyy_adj hik]
    change _ = 2*(inner ℝ a ψ + inner ℝ d ψ)
    ring
  have hm : ‖ψ-P.J i (P.J j ψ)‖^2 = 2*(1-P.z ψ i j) := by
    rw [norm_sub_sq_real, P.normJ, P.normJ, hψ, P.skew]
    unfold z
    ring
  have hz : 0 ≤ 1-P.z ψ i j := by linarith only [hm, sq_nonneg ‖ψ-P.J i (P.J j ψ)‖]
  have hh := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (a+d) (ψ-P.J i (P.J j ψ))) 2
  rw [sq_abs, hsum, mul_pow ‖a+d‖, hn, hm] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt hz]
  unfold b at hh
  linarith only [hh]

variable [Fintype V] (G : Graph V)

private lemma tri_star (hψ : ‖ψ‖ = 1) (loopless : ∀ i, G.q i i = 0) (hij : i ≠ j) :
    |inner ℝ (P.tri i j ψ) (P.star G ψ i) - 2*G.q i j*inner ℝ (P.tri i j ψ) ψ| ≤
      (1-G.q i j)*(‖P.tri i j ψ‖ * Real.sqrt (1-P.z ψ i j)) := by
  classical
  let f := fun k => G.q i k * inner ℝ (P.tri i j ψ) (P.pair ψ i k)
  have he : inner ℝ (P.tri i j ψ) (P.star G ψ i) - 2*G.q i j*inner ℝ (P.tri i j ψ) ψ =
      ∑ k ∈ Finset.univ.erase j, f k := by
    have hu : inner ℝ (P.tri i j ψ) (P.star G ψ i) = ∑ k, f k := by
      simp only [star, inner_sum, real_inner_smul_right, f]
    rw [hu, ← Finset.sum_erase_add _ f (Finset.mem_univ j)]
    have hf : f j = 2*G.q i j*inner ℝ (P.tri i j ψ) ψ := by
      unfold f
      rw [P.tri_pair hij]
      ring
    rw [hf, add_sub_cancel_right]
  have hw : 1-G.q i j = ∑ k ∈ Finset.univ.erase j, G.q i k := by
    have hh := Finset.sum_erase_add _ (G.q i) (Finset.mem_univ j)
    rw [G.row] at hh
    exact (eq_sub_of_add_eq hh).symm
  rw [he, hw, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro k hk
  by_cases hik : i = k
  · subst k
    simp [f, loopless]
  unfold f
  rw [abs_mul, abs_of_nonneg (G.q0 i k)]
  exact mul_le_mul_of_nonneg_left (P.tri_mixed hij hik (Finset.mem_erase.mp hk).1.symm hψ)
    (G.q0 i k)

private lemma triplet_scalar {B X r t v u l : ℝ} (hl : 0 ≤ l) (hl' : l < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ B)
    (hx : X^2 ≤ B*u) (hr : r^2 ≤ B*v) (he : X = t*B/2 + r) :
    l*t^2*B/4 - l/(1-l)*v ≤ u := by
  have hd : 0 ≤ l/(1-l) := div_nonneg hl (sub_pos.mpr hl').le
  rcases hb.eq_or_lt with h | h
  · rw [← h]
    linarith only [hu, mul_nonneg hd hv]
  have hw := projected_reverse (A := t*B/2) (B := r) hl hl'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs, ← he] at hw
  apply le_of_mul_le_mul_left _ h
  linarith only [hw, hx, mul_le_mul_of_nonneg_left hr hd]

/-- Covariance and triplet estimates can be used simultaneously. The
resulting charge is affine in the two edge correlations. -/
theorem triplet (hψ : ‖ψ‖ = 1) (hg : P.Gram ψ g) (loopless : ∀ i, G.q i i = 0)
    (hij : i ≠ j) (m κ l : ℝ) (hl : 0 ≤ l) (hl' : l < 1) :
    2*κ*(m*P.z ψ i j - G.q i j*corr g i j) - κ^2 +
      l*(G.q i j+m-κ)^2*((1+P.z ψ i j-2*corr g i j)/4) -
      l/(1-l)*((1-G.q i j)^2/2)*((1-P.z ψ i j)/2) ≤
    (2*G.localB g i + 2*G.localT (P.z ψ) i - 4*(G.localX g i)^2)/4 + (G.localX g i-m)^2 := by
  let U := P.star G ψ i + (2*m) • ψ - (2*κ) • P.J i (P.J j ψ)
  let b := P.tri i j ψ
  let r := inner ℝ b (P.star G ψ i) - 2*G.q i j*inner ℝ b ψ
  have hb : ‖b‖^2 = 4*inner ℝ b ψ := P.tri_sq hij ψ
  have he : inner ℝ b U = (G.q i j+m-κ)*‖b‖^2/2 + r := by
    unfold r U
    rw [hb, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, P.tri_inner hij]
    ring
  have hx := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm b U) 2
  rw [sq_abs, mul_pow] at hx
  have hz : 0 ≤ 1 - P.z ψ i j := by
    have hh := abs_real_inner_le_norm (P.J i ψ) (P.J j ψ)
    rw [P.normJ, P.normJ, hψ, abs_le] at hh
    unfold z
    linarith only [hh.1]
  have hr : r^2 ≤ ‖b‖^2*((1-G.q i j)^2*(1-P.z ψ i j)) := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (P.tri_star G hψ loopless hij) 2
    rw [sq_abs, mul_pow, mul_pow ‖P.tri i j ψ‖, Real.sq_sqrt hz] at hh
    unfold r b
    linarith only [hh]
  have ht := triplet_scalar hl hl' (sq_nonneg ‖U‖) (by positivity) (sq_nonneg ‖b‖) hx hr he
  have hu : ‖U‖^2 = _ := P.recentered_sq G hψ hg loopless hij m κ
  have ho : inner ℝ b ψ = _ := P.tri_overlap (i := i) (j := j) hψ hg
  rw [hb, ho, hu] at ht
  linarith only [ht]

end QuantumXY.Pauli
end
end

section
-- QuantumXY.Axes
/-! Commutation rules for the two involutions XX and YY attached to each
edge. They anticommute exactly when the two edges meet at a single site. -/
noncomputable section
namespace QuantumXY.Pauli
open Refined
variable {V H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P : Pauli V H)

def XX (e : V × V) := (P.X e.1).comp (P.X e.2)
def YY (e : V × V) := (P.Y e.1).comp (P.Y e.2)

private lemma xc (i j : V) (x : H) : P.X i (P.X j x) = P.X j (P.X i x) := by
  by_cases h : i = j
  · rw [h]
  exact P.xx h x

private lemma yc (i j : V) (x : H) : P.Y i (P.Y j x) = P.Y j (P.Y i x) := by
  by_cases h : i = j
  · rw [h]
  exact P.yy h x

lemma XX_adj (e : V × V) (x y : H) : inner ℝ (P.XX e x) y = inner ℝ x (P.XX e y) := by
  simp only [XX,LinearMap.comp_apply,P.adjX]
  rw [P.xc e.1 e.2]

lemma YY_adj (e : V × V) (x y : H) : inner ℝ (P.YY e x) y = inner ℝ x (P.YY e y) := by
  simp only [YY,LinearMap.comp_apply,P.adjY]
  rw [P.yc e.1 e.2]

lemma XX_sq (e : V × V) (x : H) : P.XX e (P.XX e x) = x := by
  simp only [XX,LinearMap.comp_apply]
  rw [P.xc e.2 e.1,P.sqX,P.sqX]

lemma YY_sq (e : V × V) (x : H) : P.YY e (P.YY e x) = x := by
  simp only [YY,LinearMap.comp_apply]
  rw [P.yc e.2 e.1,P.sqY,P.sqY]

lemma XX_comm (e f : V × V) (x : H) : P.XX e (P.XX f x) = P.XX f (P.XX e x) := by
  simp only [XX,LinearMap.comp_apply]
  rw [P.xc e.2 f.1,P.xc e.1 f.1,P.xc e.2 f.2,P.xc e.1 f.2]

lemma YY_comm (e f : V × V) (x : H) : P.YY e (P.YY f x) = P.YY f (P.YY e x) := by
  simp only [YY,LinearMap.comp_apply]
  rw [P.yc e.2 f.1,P.yc e.1 f.1,P.yc e.2 f.2,P.yc e.1 f.2]

lemma axis_same {e : V × V} (he : e.1 ≠ e.2) (x : H) :
    P.XX e (P.YY e x) = P.YY e (P.XX e x) := by
  simp only [XX,YY,LinearMap.comp_apply]
  rw [P.xy he.symm,← P.xy he]
  simp only [P.anti,map_neg,neg_neg]

lemma axis_apart {e f : V × V} (h : ¬ touch e f) (x : H) :
    P.XX e (P.YY f x) = P.YY f (P.XX e x) := by
  unfold touch at h
  push Not at h
  simp only [XX,YY,LinearMap.comp_apply]
  rw [P.xy h.2.1.symm,P.xy h.1.symm,P.xy h.2.2.2.symm,P.xy h.2.2.1.symm]

private lemma axis_first {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : H) :
    P.XX (i,j) (P.YY (i,k) x) = -P.YY (i,k) (P.XX (i,j) x) := by
  change P.X i (P.X j (P.Y i (P.Y k x))) = -P.Y i (P.Y k (P.X i (P.X j x)))
  rw [P.xy hij.symm,P.xy hjk,← P.xy hik,P.anti,neg_neg]

lemma axis_near {e f : V × V} (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2)
    (ht : touch e f) (hne : e ≠ f) (hr : e ≠ f.swap) (x : H) :
    P.XX e (P.YY f x) = -P.YY f (P.XX e x) := by
  obtain ⟨i,j⟩ := e
  obtain ⟨k,l⟩ := f
  simp only [touch,Prod.swap_prod_mk,ne_eq,Prod.mk.injEq] at he hf ht hne hr
  have xs : ∀ a b, P.XX (a,b) = P.XX (b,a) := fun a b => LinearMap.ext (P.xc a b)
  have ys : ∀ a b, P.YY (a,b) = P.YY (b,a) := fun a b => LinearMap.ext (P.yc a b)
  rcases ht with h | h | h | h
  · subst k
    exact P.axis_first he hf (by grind) x
  · subst k
    rw [xs i j]
    exact P.axis_first (Ne.symm he) hf (by grind) x
  · subst l
    rw [ys k i]
    exact P.axis_first he (Ne.symm hf) (by grind) x
  · subst l
    rw [xs i j,ys k j]
    exact P.axis_first (Ne.symm he) (Ne.symm hf) (by grind) x

end QuantumXY.Pauli
end
end

section
-- QuantumXY.Singlet
/-! Local singlet projections. On disjoint edges they commute. If two
edges have just one common vertex the compression of one projection to
the other's range is one quarter of the identity in quadratic form. -/
noncomputable section
namespace QuantumXY.Pauli
open Refined
variable {V H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P : Pauli V H)

def sing (e : V × V) : H →ₗ[ℝ] H :=
  (1/4 : ℝ) • (LinearMap.id - P.XX e - P.YY e + (P.XX e).comp (P.YY e))

lemma sing_apply (e : V × V) (x : H) :
    P.sing e x = (1/4 : ℝ) • (x - P.XX e x - P.YY e x + P.XX e (P.YY e x)) := rfl

variable {e f : V × V}

lemma sing_adj (he : e.1 ≠ e.2) (x y : H) :
    inner ℝ (P.sing e x) y = inner ℝ x (P.sing e y) := by
  simp only [sing_apply,real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_sub_left,
    inner_add_right,inner_sub_right,P.XX_adj,P.YY_adj,P.axis_same he]

lemma sing_X (e : V × V) (x : H) : P.XX e (P.sing e x) = -P.sing e x := by
  simp only [sing_apply,map_smul,map_add,map_sub,P.XX_sq]
  module

lemma sing_Y (he : e.1 ≠ e.2) (x : H) : P.YY e (P.sing e x) = -P.sing e x := by
  simp only [sing_apply,map_smul,map_add,map_sub,← P.axis_same he,P.YY_sq]
  module

lemma sing_sq (he : e.1 ≠ e.2) (x : H) : P.sing e (P.sing e x) = P.sing e x := by
  rw [P.sing_apply e (P.sing e x),P.sing_Y he,P.sing_X,map_neg,P.sing_X]
  module

lemma sing_norm (he : e.1 ≠ e.2) (x : H) : ‖P.sing e x‖^2 = inner ℝ x (P.sing e x) := by
  rw [← real_inner_self_eq_norm_sq,P.sing_adj he,P.sing_sq he]

theorem sing_energy {i j : V} (h : i ≠ j) (x : H) :
    4*‖P.sing (i,j) x‖^2 = ‖x‖^2 - inner ℝ x (P.pair x i j) + P.z x i j := by
  have hh : inner ℝ x (P.XX (i,j) (P.YY (i,j) x)) = P.z x i j := by
    rw [← P.XX_adj]
    exact P.cross x h j
  rw [P.sing_norm (e := (i,j)) h, P.sing_apply, real_inner_smul_right,inner_add_right,
    inner_sub_right,inner_sub_right,hh,real_inner_self_eq_norm_sq]
  change _ = _ - inner ℝ x (P.XX (i,j) x + P.YY (i,j) x) + _
  rw [inner_add_right]
  ring

lemma sing_apart (h : ¬ touch e f) (x : H) : P.sing e (P.sing f x) = P.sing f (P.sing e x) := by
  have hr : ¬ touch f e := by unfold touch at *; grind
  have ha : ∀ a, P.XX e (P.sing f a) = P.sing f (P.XX e a) := by
    intro a
    simp only [sing_apply,map_smul,map_add,map_sub,P.XX_comm e f,P.axis_apart h]
  have hb : ∀ a, P.YY e (P.sing f a) = P.sing f (P.YY e a) := by
    intro a
    simp only [sing_apply,map_smul,map_add,map_sub,P.YY_comm e f,← P.axis_apart hr]
  rw [P.sing_apply e, P.sing_apply e]
  simp only [map_smul,map_add,map_sub,ha,hb]

theorem sing_overlap (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2)
    (ht : touch e f) (hne : e ≠ f) (hr : e ≠ f.swap) (x : H) :
    ‖P.sing f (P.sing e x)‖^2 = ‖P.sing e x‖^2/4 := by
  let a := P.sing e x
  have hx : P.XX e a = -a := P.sing_X e x
  have hy : P.YY e a = -a := P.sing_Y he x
  have ht' : touch f e := by unfold touch at *; grind
  have hr' : f ≠ e.swap := fun h => hr (by rw [h,Prod.swap_swap])
  have ha := P.axis_near he hf ht hne hr a
  have hb := P.axis_near hf he ht' hne.symm hr' a
  have hz : inner ℝ a (P.XX f a) = 0 := by
    have hh := P.YY_adj e a (P.XX f a)
    rw [← neg_eq_iff_eq_neg.mpr hb,hy,map_neg] at hh
    simp only [inner_neg_left,inner_neg_right] at hh
    linarith only [hh]
  have hw : inner ℝ a (P.YY f a) = 0 := by
    have hh := P.XX_adj e a (P.YY f a)
    rw [ha,hx,map_neg] at hh
    simp only [inner_neg_left,inner_neg_right] at hh
    linarith only [hh]
  have hu : inner ℝ a (P.XX f (P.YY f a)) = 0 := by
    have hh := P.XX_adj e a (P.XX f (P.YY f a))
    rw [P.XX_comm e f,ha,hx] at hh
    simp only [map_neg,inner_neg_left,inner_neg_right] at hh
    linarith only [hh]
  change ‖P.sing f a‖^2 = ‖a‖^2/4
  rw [P.sing_norm hf,P.sing_apply,real_inner_smul_right,inner_add_right,inner_sub_right,
    inner_sub_right,real_inner_self_eq_norm_sq,hz,hw,hu]
  ring

theorem sing_cross (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2)
    (ht : touch e f) (hne : e ≠ f) (hr : e ≠ f.swap) (x : H) :
    inner ℝ (P.sing e x) (P.sing f x) ≤ (‖P.sing e x‖^2+‖P.sing f x‖^2)/4 := by
  have hn : ‖P.sing f (P.sing e x)‖ = ‖P.sing e x‖/2 := by
    nlinarith [P.sing_overlap he hf ht hne hr x,norm_nonneg (P.sing e x),
      norm_nonneg (P.sing f (P.sing e x))]
  have hh := real_inner_le_norm (P.sing f (P.sing e x)) (P.sing f x)
  rw [P.sing_adj hf,P.sing_sq hf,hn] at hh
  linarith only [hh,sq_nonneg (‖P.sing e x‖-‖P.sing f x‖)]

end QuantumXY.Pauli
end
end

section
-- QuantumXY.Spectral
/-! A direct weighted spectral bound by induction on the edge set.
The correction on touching pairs is antisymmetric and vanishes on summing.
It charges the overlap to one endpoint of the ordered pair of edges. -/
noncomputable section
namespace QuantumXY.Pauli
open Refined
variable {V H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P : Pauli V H)

def SimpleEdges (s : Finset (V × V)) : Prop :=
  (∀ e ∈ s, e.1 ≠ e.2) ∧ (∀ e ∈ s, ∀ f ∈ s, e ≠ f.swap)

def Budget (w : V × V → ℝ) (s : Finset (V × V)) (m : ℝ) : Prop :=
  ∀ b ⊆ s, (∀ e ∈ b, ∀ f ∈ b, touch e f → e = f) → ∑ e ∈ b, w e ≤ m

open Classical in
private def skewCost (x : H) (e f : V × V) :=
  if touch e f then (‖P.sing e x‖^2 - ‖P.sing f x‖^2)/2 else 0

private def entry (x : H) (e f : V × V) :=
  2 * inner ℝ (P.sing e x) (P.sing f x) + P.skewCost x e f

variable {s : Finset (V × V)} {w : V × V → ℝ} {m : ℝ}

private lemma budget_delete (hm : Budget w s m) {e : V × V} (he : e ∈ s)
    (u : Finset (V × V)) (hs : u ⊆ s) (hu : ∀ f ∈ u, ¬ touch e f) :
    Budget w u (m - w e) := by
  classical
  intro b hb hd
  have hn : ∀ f ∈ b, ¬ touch e f := fun f hf => hu f (hb hf)
  have h := hm (insert e b) (Finset.insert_subset he (hb.trans hs)) (by
    intro a ha f hf ht
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · rfl
      exact (hn f hf ht).elim
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact (hn a ha' (by unfold touch at ht ⊢; grind)).elim
    exact hd a ha' f hf ht)
  rw [Finset.sum_insert (fun h => hn e h (Or.inl rfl))] at h
  linarith only [h]

private lemma touch_sum (hw : ∀ e, 0 ≤ w e) (hs : SimpleEdges s)
    (x : H) {e : V × V} (he : e ∈ s) (t : Finset (V × V))
    (ht : t ⊆ s) (het : e ∈ t) (hall : ∀ f ∈ t, touch e f) :
    ∑ f ∈ t, w f * P.entry x e f ≤ ((∑ f ∈ t, w f) + w e) * ‖P.sing e x‖^2 := by
  classical
  have hb : ∀ f ∈ t, P.entry x e f ≤ ‖P.sing e x‖^2 +
      if f = e then ‖P.sing e x‖^2 else 0 := by
    intro f hf
    have hh := hall f hf
    unfold entry skewCost
    rw [if_pos hh]
    by_cases h : f = e
    · subst f
      rw [if_pos rfl,real_inner_self_eq_norm_sq]
      linarith
    rw [if_neg h]
    linarith only [P.sing_cross (hs.1 e he) (hs.1 f (ht hf)) hh (Ne.symm h) (hs.2 e he f (ht hf)) x]
  refine le_trans (Finset.sum_le_sum (fun f hf => mul_le_mul_of_nonneg_left (hb f hf) (hw f))) ?_
  simp only [mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',
    het,ite_true,← Finset.sum_mul,add_mul,le_refl]

private lemma away_sum (x : H) {e : V × V} (he : e.1 ≠ e.2) (u : Finset (V × V))
    (hu : ∀ f ∈ u, ¬ touch e f) (hn : ∀ f ∈ u, f.1 ≠ f.2) :
    ∑ f ∈ u, w f * P.entry x e f =
      2 * ∑ f ∈ u, w f * ‖P.sing f (P.sing e x)‖^2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  unfold entry skewCost
  rw [if_neg (hu f hf),add_zero,P.sing_norm (hn f hf),← P.sing_apart (hu f hf),
    ← P.sing_adj he,P.sing_sq he]
  ring

private lemma skew_zero (s : Finset (V × V)) (w : V × V → ℝ) (x : H) :
    ∑ e ∈ s, w e * (∑ f ∈ s, w f * P.skewCost x e f) = 0 := by
  have hh : ∀ e f, P.skewCost x e f = -P.skewCost x f e := by
    intro e f
    have ht : touch e f ↔ touch f e := by unfold touch; grind
    unfold skewCost
    by_cases h : touch e f
    · rw [if_pos h,if_pos (ht.mp h)]
      ring
    rw [if_neg h,if_neg (mt ht.mpr h),neg_zero]
  simp only [Finset.mul_sum]
  have h := Finset.sum_comm (s := s) (t := s) (f := fun e f => w e * (w f * P.skewCost x e f))
  have h' : (∑ e ∈ s, ∑ f ∈ s, w f * (w e * P.skewCost x f e)) =
      -(∑ e ∈ s, ∑ f ∈ s, w e * (w f * P.skewCost x e f)) := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    rw [hh f e]
    ring
  linarith only [h,h']

private lemma square_sum (s : Finset (V × V)) (w : V × V → ℝ) (x : H) :
    ∑ e ∈ s, w e * (∑ f ∈ s, w f * P.entry x e f) =
      2 * ‖∑ e ∈ s, w e • P.sing e x‖^2 := by
  unfold entry
  simp only [mul_add,Finset.sum_add_distrib,P.skew_zero,add_zero]
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner,real_inner_smul_left,inner_sum,real_inner_smul_right,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  rw [real_inner_comm (P.sing e x) (P.sing f x)]
  ring

private lemma conclude {A x : H} {c : ℝ} (hc : 0 ≤ c)
    (hs : 2*‖A‖^2 ≤ c*inner ℝ x A) : 2*inner ℝ x A ≤ c*‖x‖^2 := by
  rcases le_or_gt (inner ℝ x A) 0 with h | h
  · exact (by linarith : 2*inner ℝ x A ≤ 0).trans (mul_nonneg hc (sq_nonneg _))
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x A) 2
  rw [sq_abs,mul_pow] at hh
  apply le_of_mul_le_mul_left _ h
  linarith only [hh,mul_le_mul_of_nonneg_left hs (sq_nonneg ‖x‖)]

/-- The weighted singlet bound, for arbitrary real nonnegative weights.
The budget can be any upper bound on the weights of matchings in s. -/
theorem weighted_singlet (hw : ∀ e, 0 ≤ w e) (hs : SimpleEdges s) (hm : Budget w s m)
    (x : H) :
    2 * (∑ e ∈ s, w e * ‖P.sing e x‖^2) ≤ ((∑ e ∈ s, w e) + m) * ‖x‖^2 := by
  classical
  induction s using Finset.strongInductionOn generalizing x m with
  | _ s ih =>
    let C := (∑ e ∈ s, w e) + m
    have hc : 0 ≤ C := add_nonneg (Finset.sum_nonneg fun e _ => hw e)
      (by simpa using hm ∅ (Finset.empty_subset _) (by simp))
    have row : ∀ e ∈ s, ∑ f ∈ s, w f * P.entry x e f ≤ C * ‖P.sing e x‖^2 := by
      intro e he
      let t := s.filter (touch e)
      let u := s.filter fun f => ¬ touch e f
      have hut : u ⊆ s := Finset.filter_subset _ _
      have ht : e ∈ t := Finset.mem_filter.mpr ⟨he,Or.inl rfl⟩
      have hu : ∀ f ∈ u, ¬ touch e f := fun _ h => (Finset.mem_filter.mp h).2
      have hsu : SimpleEdges u :=
        ⟨fun a ha => hs.1 a (hut ha),fun a ha b hb => hs.2 a (hut ha) b (hut hb)⟩
      have hi := ih u ⟨hut,fun h => hu e (h he) (Or.inl rfl)⟩ hsu
        (budget_delete hm he u hut hu) (P.sing e x)
      have hd := P.touch_sum hw hs x he t (Finset.filter_subset _ _) ht
        (fun _ h => (Finset.mem_filter.mp h).2)
      have hsplit : (∑ f ∈ t, w f) + (∑ f ∈ u, w f) = ∑ f ∈ s, w f :=
        Finset.sum_filter_add_sum_filter_not s (touch e) w
      rw [← Finset.sum_filter_add_sum_filter_not s (touch e)]
      change (∑ f ∈ t, w f * P.entry x e f) + (∑ f ∈ u, w f * P.entry x e f) ≤ _
      rw [P.away_sum x (hs.1 e he) u hu hsu.1]
      unfold C
      rw [← hsplit]
      linarith only [hd,hi]
    have hb := Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (row e he) (hw e)
    rw [P.square_sum] at hb
    let a := ∑ e ∈ s, w e • P.sing e x
    have ha : inner ℝ x a = ∑ e ∈ s, w e * ‖P.sing e x‖^2 := by
      unfold a
      rw [inner_sum]
      exact Finset.sum_congr rfl fun e he => by rw [real_inner_smul_right,P.sing_norm (hs.1 e he)]
    rw [← ha]
    apply conclude hc
    rw [ha,Finset.mul_sum]
    exact hb.trans_eq (Finset.sum_congr rfl fun e _ => mul_left_comm _ _ _)

end QuantumXY.Pauli
end
end

section
-- QuantumXY.SpectralArc
/-! Move the weighted spectral inequality to the reversible graph model.
Use a single orientation of the retained positive arcs, with no bipartite
assumption, and compare the resulting matchings to the original graph. -/
noncomputable section
namespace QuantumXY.Pauli
open Refined
variable {V H : Type*} [Fintype V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (P : Pauli V H) (G : Graph V)

private def value (x : H) (i j : V) :=
  -inner ℝ x (P.pair x i j) + P.z x i j - 1

omit [Fintype V] in
private lemma value_symm (x : H) (i j : V) : P.value x i j = P.value x j i := by
  by_cases h : i = j
  · rw [h]
  unfold value pair z
  rw [P.xx h,P.yy h,real_inner_comm (P.J i x)]

private lemma orient (loopless : ∀ i, G.q i i = 0)
    (keep : V → V → ℝ) (sym : ∀ i j, keep i j = keep j i)
    (bin : ∀ i j, keep i j = 0 ∨ keep i j = 1)
    (g : V → V → ℝ) (hg : ∀ i j, g i j = g j i) :
    ∃ s : Finset (V × V), SimpleEdges s ∧ (∀ e ∈ s, 0 < weight G e) ∧
      G.arc (fun i j => keep i j * g i j) = 2 * ∑ e ∈ s, weight G e * g e.1 e.2 := by
  classical
  let r := Fintype.equivFin V
  let a := fun e : V × V => r e.1 < r e.2 ∧ keep e.1 e.2 = 1 ∧ 0 < weight G e
  let s := Finset.univ.filter a
  have ha : ∀ e ∈ s, a e := fun _ h => (Finset.mem_filter.mp h).2
  have hs : SimpleEdges s := by
    constructor
    · intro e he h
      have hh := (ha e he).1
      rw [h] at hh
      exact lt_irrefl _ hh
    intro e he f hf h
    subst e
    exact (not_lt.mpr (ha f hf).1.le) (ha _ he).1
  refine ⟨s,hs,fun e he => (ha e he).2.2,?_⟩
  let d := fun i j => if a (i,j) then g i j else 0
  have hd : G.arc d = ∑ e ∈ s, weight G e * g e.1 e.2 := by
    rw [arc_sum]
    unfold s
    rw [Finset.sum_filter]
    simp only [d,a,mul_ite,mul_zero]
  rw [← hd,two_mul,← G.swap d]
  have hh : G.arc (fun i j => d j i) = G.arc d := G.swap d
  conv_rhs => rhs; rw [hh]
  rw [← Graph.arc_add,arc_sum,arc_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i,j⟩ _
  rcases (weight_nonneg G (i,j)).eq_or_lt with h | h
  · rw [← h,zero_mul,zero_mul]
  have hr : 0 < weight G (j,i) := by
    unfold weight at h ⊢
    rw [G.balance j i]
    exact h
  have hn : r i ≠ r j := by
    intro he
    have hij := r.injective he
    subst j
    simp [weight,loopless] at h
  change _ * (keep i j * g i j) = _ * (d j i + d i j)
  rcases bin i j with hk | hk <;> rcases lt_or_gt_of_ne hn with hl | hl <;>
    simp [d,a,← sym i j,← hg i j,hk,h,hr,hl,not_lt.mpr hl.le]

/-- Reweighting by any symmetric nonnegative score is allowed. -/
theorem spectral_profit (loopless : ∀ i, G.q i i = 0) {m : ℝ} {σ : V → V → ℝ}
    (hn : ∀ i j, 0 ≤ σ i j) (hsym : ∀ i j, σ i j = σ j i)
    (best : ∀ b : Matching G, b.profit σ ≤ m) {ψ : H} (hψ : ‖ψ‖ = 1)
    (keep : V → V → ℝ) (sym : ∀ i j, keep i j = keep j i)
    (bin : ∀ i j, keep i j = 0 ∨ keep i j = 1) :
    G.arc (fun i j => keep i j * σ i j * (-inner ℝ ψ (P.pair ψ i j) + P.z ψ i j - 1)) ≤ 2*m := by
  let w := fun e : V × V => weight G e * σ e.1 e.2
  have hw : ∀ e, 0 ≤ w e := fun e => mul_nonneg (weight_nonneg _ _) (hn _ _)
  obtain ⟨s,hs,hp,he⟩ := orient G loopless keep sym bin (fun i j => σ i j * P.value ψ i j)
    (fun i j => by rw [hsym i j,P.value_symm ψ i j])
  have hm : Budget w s (m/2) := by
    intro b hb hd
    have h := best ⟨b,fun e he => hp e (hb he),hd⟩
    change (∑ e ∈ b, 2*weight G e*σ e.1 e.2) ≤ m at h
    simp only [mul_assoc,← Finset.mul_sum] at h
    unfold w
    linarith
  have h := P.weighted_singlet hw hs hm ψ
  rw [hψ,one_pow,mul_one] at h
  have hv : ∑ e ∈ s, weight G e * (σ e.1 e.2 * P.value ψ e.1 e.2) =
      4 * (∑ e ∈ s, w e * ‖P.sing e ψ‖^2) - 2 * ∑ e ∈ s, w e := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    rintro ⟨i,j⟩ hij
    have ht := P.sing_energy (i := i) (j := j) (hs.1 _ hij) ψ
    rw [hψ,one_pow] at ht
    unfold value w
    linarith only [congrArg (weight G (i,j)*σ i j * ·) ht]
  change G.arc (fun i j => keep i j * σ i j * P.value ψ i j) ≤ _
  simp only [mul_assoc]
  rw [he,hv]
  linarith only [h]

/-- Every matching budget bounds the spectral test on every subset. -/
theorem spectral (loopless : ∀ i, G.q i i = 0) {m : ℝ}
    (best : ∀ b : Matching G, b.mass ≤ m) {ψ : H} (hψ : ‖ψ‖ = 1)
    (keep : V → V → ℝ) (sym : ∀ i j, keep i j = keep j i)
    (bin : ∀ i j, keep i j = 0 ∨ keep i j = 1) :
    G.arc (fun i j => keep i j * (-inner ℝ ψ (P.pair ψ i j) + P.z ψ i j - 1)) ≤ 2*m := by
  simpa only [mul_one] using P.spectral_profit G loopless (σ := fun _ _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ => rfl) best hψ keep sym bin

end QuantumXY.Pauli
end
end

section
-- QuantumXY.WeightedGain
/-! Spectral lower bound on the profit of the matching chosen with
nonnegative scores. The retained edges have positive singlet excess. -/
noncomputable section
namespace QuantumXY.Pauli

variable {V H R : Type*} [Fintype V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup R] [InnerProductSpace ℝ R] (P : Pauli V H) (G : Graph V)
  {ψ : H} {g : V → R} {σ : V → V → ℝ} {b : Matching G}

/-- A maximum-profit matching dominates the mean score times the
positive singlet excess of any quantum state. -/
theorem singlet_profit (loopless : ∀ i, G.q i i = 0)
    (hψ : ‖ψ‖ = 1) (hg : P.Gram ψ g)
    (hn : ∀ i j, 0 ≤ σ i j) (hsym : ∀ i j, σ i j = σ j i)
    (best : ∀ a : Matching G, a.profit σ ≤ b.profit σ) :
    G.arc (fun i j ↦ σ i j * Refined.singlet (corr g i j) (P.z ψ i j)) ≤ b.profit σ := by
  let keep := fun i j ↦ if 0 < 2*corr g i j + P.z ψ i j - 1 then (1 : ℝ) else 0
  have sym (i j : V) : keep i j = keep j i := by
    unfold keep corr z
    rw [real_inner_comm (g i),real_inner_comm (P.J i ψ)]
  have bin (i j : V) : keep i j = 0 ∨ keep i j = 1 := by
    unfold keep
    split <;> simp
  have he (i j : V) : keep i j * σ i j * (-inner ℝ ψ (P.pair ψ i j) + P.z ψ i j - 1) =
      2 * (σ i j * Refined.singlet (corr g i j) (P.z ψ i j)) := by
    rw [P.expectation hg]
    unfold keep Refined.singlet
    split
    · rename_i h
      rw [max_eq_right (by linarith : 0 ≤ (2*corr g i j + P.z ψ i j - 1)/2)]
      ring
    · rename_i h
      rw [max_eq_left (by linarith : (2*corr g i j + P.z ψ i j - 1)/2 ≤ 0)]
      ring
  have h := P.spectral_profit G loopless hn hsym best hψ keep sym bin
  simp only [he,Graph.arc_mul] at h
  exact le_of_mul_le_mul_left h (by norm_num : (0 : ℝ) < 2)

end QuantumXY.Pauli
end
end

section
-- QuantumXY.Diagonal
/-! Deriving the diagonal and two-vertex constraints from positivity.
Strictly positive vertex masses are a hypothesis here. `Weights.prepare` obtains
them by padding the weights, which keeps isolated vertices in the register. -/
noncomputable section
namespace QuantumXY.Graph
variable {V H : Type*} [Fintype V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def spike [DecidableEq V] (i : V) (x : H) (k : V) : H :=
  if k = i then x else 0

variable (G : Graph V)

private lemma spike_form [DecidableEq V] (y : V → ℝ) (i j : V) (x z : H) :
    G.form y (spike i x) (spike j z) =
      G.μ i * ((if i = j then y i else 0) + G.q i j) * inner ℝ x z := by
  have he : G.nbr (spike j z) i = G.q i j • z := by
    simp [nbr,spike,smul_ite]
  unfold form mean
  rw [Finset.sum_eq_single i]
  · simp only [action,he]
    simp only [spike, ite_true, inner_add_right, real_inner_smul_right]
    split
    · ring
    · rw [inner_zero_right]
      ring
  · intro k _ hki
    simp [spike,hki]
  · simp

theorem psd_constraints (hμ : ∀ i, 0 < G.μ i) (loopless : ∀ i, G.q i i = 0)
    {w : V → H} (hw : ∀ i, ‖w i‖ = 1) {y : V → ℝ} (psd : ∀ f : V → H, 0 ≤ G.form y f f) :
    (∀ i, 0 ≤ y i) ∧ (∀ i j, G.q i j * G.q j i ≤ y i * y j) := by
  classical
  have hy : ∀ i, 0 ≤ y i := by
    intro i
    have h := psd (spike i (w i))
    rw [spike_form, if_pos rfl, loopless, add_zero, real_inner_self_eq_norm_sq, hw,
      one_pow, mul_one] at h
    exact nonneg_of_mul_nonneg_right h (hμ i)
  refine ⟨hy,fun i j => ?_⟩
  by_cases hij : i = j
  · subst j
    rw [loopless, mul_zero]
    exact mul_self_nonneg _
  have ht : ∀ r : ℝ, 0 ≤ (G.μ i*y i)*(r*r) + (-2*G.μ i*G.q i j)*r + G.μ j*y j := by
    intro r
    let a := spike i (r • w i)
    let b := spike j (w i)
    have h := psd (a-b)
    rw [form_sub, G.form_symm y (a-b) a, form_sub, G.form_symm y (a-b) b, form_sub,
      G.form_symm y b a] at h
    unfold a b at h
    simp only [spike_form,ite_true,if_neg hij,loopless,real_inner_smul_left,
      real_inner_smul_right] at h
    simp only [real_inner_self_eq_norm_sq,hw] at h
    linarith only [h]
  have h := discrim_le_zero ht
  unfold discrim at h
  apply le_of_mul_le_mul_left _ (mul_pos (hμ i) (hμ j))
  linarith only [h,congrArg (G.μ i*G.q i j * ·) (G.balance i j)]

/-- The gap vanishes at the exact maximizer, so the Schur bound forces
each individual row residual to vanish. -/
theorem psd_dual (hμ : ∀ i, 0 < G.μ i) (loopless : ∀ i, G.q i i = 0)
    {w : V → H} (hw : ∀ i, ‖w i‖ = 1)
    (psd : ∀ f : V → H, 0 ≤ G.form (G.localX w) f f) :
    G.Dual (G.localX w) w := by
  obtain ⟨hy,hm⟩ := G.psd_constraints hμ loopless hw psd
  refine ⟨hy,psd,hm,hw,fun i => ?_⟩
  have h := G.schur hy psd w
  rw [form_unit G _ hw,show mean G.μ (G.localX w) = G.arc (corr w) from rfl,sub_self] at h
  have hn : ∀ j, 0 ≤ G.μ j * ((G.err (G.localX w) w j)^2 / (1+G.localX w j)) := by
    intro j
    have := hy j
    have := hμ j
    positivity
  have hi := (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)).trans h
  have he := (mul_eq_zero.mp (le_antisymm hi (hn i))).resolve_left (hμ i).ne'
  have hp : 0 < 1+G.localX w i := by linarith [hy i]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp he).resolve_right hp.ne'))

end QuantumXY.Graph
end
end

section
-- QuantumXY.Compact
/-! Compact attainment of the vector program in dimension at most the number
of vertices. The span of any family of vectors fits in this space. -/
noncomputable section
namespace QuantumXY.Graph
open Module

variable {V H : Type*} [Fintype V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every finite Gram matrix can be realized in the fixed ambient space. -/
theorem compress (x : V → H) :
    ∃ z : V → EuclideanSpace ℝ V, (∀ i, ‖z i‖ = ‖x i‖) ∧
      ∀ i j, inner ℝ (z i) (z j) = inner ℝ (x i) (x j) := by
  classical
  let S := Submodule.span ℝ (Set.range x)
  let a : V → S := fun i => ⟨x i,Submodule.subset_span (Set.mem_range_self i)⟩
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  let b := stdOrthonormalBasis ℝ S
  have hd : finrank ℝ S ≤ Fintype.card V := finrank_range_le_card x
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (finrank ℝ S)) ≤ Fintype.card V by simpa using hd)
  let u := (EuclideanSpace.basisFun V ℝ) ∘ e
  have hu : Orthonormal ℝ u := (EuclideanSpace.basisFun V ℝ).orthonormal.comp e e.injective
  let z := fun i => ∑ k, inner ℝ (b k) (a i) • u k
  have hz : ∀ i j, inner ℝ (z i) (z j) = inner ℝ (x i) (x j) := by
    intro i j
    unfold z
    rw [hu.inner_sum (fun k => inner ℝ (b k) (a i)) (fun k => inner ℝ (b k) (a j))]
    change _ = inner ℝ (a i) (a j)
    simpa only [conj_trivial, real_inner_comm (a i)] using b.sum_inner_mul_inner (a i) (a j)
  refine ⟨z,fun i => ?_,hz⟩
  have hh := hz i i
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg (z i),norm_nonneg (x i)]

variable (G : Graph V)

/-- The compact vector program attains its maximum. -/
theorem exists_max :
    ∃ w : V → EuclideanSpace ℝ V, (∀ i, ‖w i‖ = 1) ∧
      ∀ v : V → EuclideanSpace ℝ V, (∀ i, ‖v i‖ = 1) →
        G.arc (corr v) ≤ G.arc (corr w) := by
  let C := {v : V → EuclideanSpace ℝ V | ∀ i, ‖v i‖ = 1}
  have hc : IsCompact C := by
    simpa only [Metric.mem_sphere,dist_zero_right] using
      isCompact_pi_infinite (s := fun _ : V => Metric.sphere (0 : EuclideanSpace ℝ V) 1)
        (fun _ => isCompact_sphere _ _)
  have hn : C.Nonempty :=
    ⟨EuclideanSpace.basisFun V ℝ,(EuclideanSpace.basisFun V ℝ).orthonormal.1⟩
  have ht : Continuous (fun v : V → EuclideanSpace ℝ V => G.arc (corr v)) := by
    unfold arc mean corr
    fun_prop
  obtain ⟨w, hw, hmax⟩ := hc.exists_isMaxOn hn ht.continuousOn
  exact ⟨w,hw,fun v hv => hmax (show v ∈ C from hv)⟩

end QuantumXY.Graph
end
end

section
-- QuantumXY.Perturb
/-! A rational variation of a maximizing vector family. Perturb each
vertex in an orthogonal copy of the ambient space, preserving unit norms
exactly. The coefficient at second order is the full dual quadratic form. -/
noncomputable section
namespace QuantumXY.Graph
open Filter Topology

variable {V H : Type*} [Fintype V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def vary (w f : V → H) (t : ℝ) (i : V) : WithLp 2 (H × H) :=
  WithLp.toLp 2 (((1-t^2*‖f i‖^2)/(1+t^2*‖f i‖^2)) • w i,
                 (2*t/(1+t^2*‖f i‖^2)) • f i)

private def slope (w f : V → H) (t : ℝ) (i j : V) :=
  (2*inner ℝ (f i) (f j)+(‖f i‖^2+‖f j‖^2)*corr w i j) /
    ((1+t^2*‖f i‖^2)*(1+t^2*‖f j‖^2))

omit [Fintype V] in
private lemma vary_eq (w f : V → H) (t : ℝ) (i j : V) :
    corr w i j - corr (vary w f t) i j = 2*t^2*slope w f t i j := by
  simp only [corr,vary,slope,WithLp.prod_inner_apply,
    real_inner_smul_left,real_inner_smul_right]
  field_simp
  ring

omit [Fintype V] in
private lemma vary_unit {w : V → H} (hw : ∀ i, ‖w i‖ = 1) (f : V → H) (t : ℝ) (i : V) :
    ‖vary w f t i‖ = 1 := by
  have h := vary_eq w f t i i
  have he : slope w f t i i = 0 := by
    unfold slope corr
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hw]
    ring
  rw [he,mul_zero] at h
  unfold corr at h
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hw] at h
  nlinarith [norm_nonneg (vary w f t i)]

variable (G : Graph V)

private lemma slope_zero (w f : V → H) :
    G.arc (slope w f 0) = 2*G.form (G.localX w) f f := by
  let d := fun i j => ‖f i‖^2*corr w i j
  have hs : slope w f 0 = fun i j => 2*inner ℝ (f i) (f j) + d i j + d j i := by
    funext i j
    unfold slope d corr
    rw [real_inner_comm (w j) (w i)]
    ring
  have hd : G.arc d = mean G.μ (fun i => G.localX w i * inner ℝ (f i) (f i)) := by
    unfold arc d localX
    congr 1
    funext i
    rw [mean_mul,real_inner_self_eq_norm_sq,mul_comm]
  rw [hs,arc_add,arc_add,G.swap d,hd,arc_mul,form_expand]
  ring

/-- Dual positivity follows from optimality, by evaluating the continuous
difference quotient at zero. -/
theorem optimal_psd {w : V → EuclideanSpace ℝ V} (hw : ∀ i, ‖w i‖ = 1)
    (best : ∀ v : V → EuclideanSpace ℝ V, (∀ i, ‖v i‖ = 1) →
      G.arc (corr v) ≤ G.arc (corr w)) (f : V → EuclideanSpace ℝ V) :
    0 ≤ G.form (G.localX w) f f := by
  have nonneg : ∀ t : ℝ, 0 < t → 0 ≤ G.arc (slope w f t) := by
    intro t ht
    obtain ⟨z,hz,hinner⟩ := compress (vary w f t)
    have h := best z (fun i => (hz i).trans (vary_unit hw f t i))
    have he : corr z = corr (vary w f t) := by
      funext i j
      exact congrArg Neg.neg (hinner i j)
    rw [he] at h
    have hh := sub_nonneg.mpr h
    rw [← arc_sub] at hh
    simp only [vary_eq,arc_mul] at hh
    exact nonneg_of_mul_nonneg_right hh (by positivity : 0 < 2*t^2)
  have hc : Continuous (fun t => G.arc (slope w f t)) := by
    have hs : ∀ i j, Continuous (fun t => slope w f t i j) := by
      intro i j
      have hc : Continuous (fun t : ℝ => (1+t^2*‖f i‖^2)*(1+t^2*‖f j‖^2)) := by
        fun_prop
      have hn : ∀ t : ℝ, (1+t^2*‖f i‖^2)*(1+t^2*‖f j‖^2) ≠ 0 := by
        intro t
        positivity
      exact (continuous_const (y := 2*inner ℝ (f i) (f j)+(‖f i‖^2+‖f j‖^2)*corr w i j)).div hc hn
    unfold arc mean
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_finsetSum _
      (fun j _ => continuous_const.mul (hs i j))))
  have h := ge_of_tendsto ((hc.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))) (eventually_mem_nhdsWithin.mono fun t ht => nonneg t ht)
  rw [slope_zero] at h
  linarith

end QuantumXY.Graph
end
end

section
-- QuantumXY.Primal
/-! An optimum and its complementary dual exist on every loopless graph
with positive vertex masses. Only primal accuracy is needed for the score. -/
noncomputable section
namespace QuantumXY.Graph
variable {V : Type*} [Fintype V] (G : Graph V)

/-- The graph and the desired tolerance determine this predicate without
reference to any quantum state, dual certificate or rounding outcome. -/
def Primal (v : V → EuclideanSpace ℝ V) (ε : ℝ) : Prop :=
  (∀ i, ‖v i‖ = 1) ∧ ∀ u : V → EuclideanSpace ℝ V, (∀ i, ‖u i‖ = 1) →
    G.arc (corr u) - G.arc (corr v) ≤ ε

theorem exists_dual (hμ : ∀ i, 0 < G.μ i) (loopless : ∀ i, G.q i i = 0) :
    ∃ w : V → EuclideanSpace ℝ V, G.Dual (G.localX w) w := by
  obtain ⟨w,hw,best⟩ := G.exists_max
  exact ⟨w,G.psd_dual hμ loopless hw (G.optimal_psd hw best)⟩

theorem exists_primal {ε : ℝ} (hε : 0 ≤ ε) : ∃ v, G.Primal v ε := by
  obtain ⟨w,hw,best⟩ := G.exists_max
  exact ⟨w,hw,fun v hv => (sub_nonpos.mpr (best v hv)).trans hε⟩

end QuantumXY.Graph
end
end

section
-- QuantumXY.GlobalGain
/-! From the local triplet test to the gain of the two matchings. The
dual scores and the projection parameters occur only in the analysis. -/
noncomputable section
namespace QuantumXY.Refined

variable {V H : Type*} [Fintype V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The matching for the dual scores is used in the analysis alone. Both
its cut and singlet bounds transfer to the primal-score matching. -/
theorem global_gain (cert : Uniform) (P : Pauli V H) (G : Graph V)
    {ψ : H} {g v : V → EuclideanSpace ℝ V} (hμ : ∀ i, 0 < G.μ i)
    (loopless : ∀ i, G.q i i = 0) (hψ : ‖ψ‖ = 1) (hg : P.Gram ψ g)
    (hv : G.Primal v (1/10^22)) (a b : Matching G)
    (ha : ∀ d : Matching G, d.mass ≤ a.mass)
    (hb : ∀ d : Matching G, d.profit (Matching.net G v) ≤ b.profit (Matching.net G v)) :
    745/1000 * G.energy g ≤ (1-c)*b.energy v + c*(1+2*a.mass) - 1/10^6 := by
  obtain ⟨w,D⟩ := G.exists_dual hμ loopless
  have gap := hv.2 w D.unit
  rw [D.value] at gap
  have henergy := b.lower v loopless hv.1
  rcases le_total (G.energy g) 1 with h | h
  · have hy : 0 ≤ mean G.μ (G.localX w) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (G.μ0 i) (D.nonneg i)
    have hm : 0 ≤ a.mass := Finset.sum_nonneg fun e _ ↦
      mul_nonneg (mul_nonneg (by norm_num) (weight_nonneg G e)) zero_le_one
    have hn : 0 ≤ b.profit (Matching.net G v) := Finset.sum_nonneg fun e _ ↦
      mul_nonneg (mul_nonneg (by norm_num) (weight_nonneg G e)) (Matching.net_nonneg G v _ _)
    have he := G.arc_mono (f := fun _ _ ↦ 0)
      (g := fun i j ↦ excess signedMoment (corr v i j))
      (fun i j ↦ excess_nonneg signed_phase (corr_bounds hv.1 i j).1 (corr_bounds hv.1 i j).2)
    rw [Graph.arc_const] at he
    unfold α θ δ at henergy
    unfold c
    linarith only [h, gap, hy, hm, hn, he, henergy]
  have hspec := P.spectral G loopless (m := a.mass) ha hψ
  simp only [P.expectation hg, neg_mul, neg_neg] at hspec
  have hspin := P.spin G hψ hg loopless hspec
  have hσ (i j : V) : 0 ≤ dualScore G (G.localX w) v i j := score_nonneg _ _ _ _ _
  obtain ⟨d,hd⟩ := Matching.maximum G (dualScore G (G.localX w) v)
  have hcut := tilted_pack P G hψ hv.1 (dualScore G (G.localX w) v) hd
  have hsing := P.singlet_profit G loopless hψ hg hσ (dualScore_symm G _ _) (b := d) hd
  have hgain := triplet_gain_bound cert P hψ loopless hspin D hv.1 gap
    (fun i j hij κ l hl hl' => P.triplet G hψ hg loopless hij (center (G.localX w i)) κ l hl hl')
    hcut hsing
  have hnet := score_transfer G (G.localX w) v b d loopless hv.1 hb
  have herr := (D.stability hv.1 gap).trans (show Real.sqrt (2*(1/10^22)) ≤ 3/(2*10^11)
    from Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  unfold lower γ c at hgain
  unfold α at hgain henergy
  unfold c
  unfold δ at hnet
  linarith only [hgain, hnet, henergy, herr, h]

end QuantumXY.Refined
end
end

section
-- QuantumXY.Domain
namespace QuantumXY.Refined.Cert
noncomputable section

/-- All constraints used by the local check, ordered so that r ≤ q. -/
structure Point where
  t : ℝ
  y : ℝ
  v : ℝ
  q : ℝ
  r : ℝ
  y0 : 0 ≤ y
  y1 : y ≤ 1
  v0 : 0 ≤ v
  v1 : v ≤ 1
  q0 : 0 ≤ q
  r0 : 0 ≤ r
  order : r ≤ q
  minor : q*r ≤ y*v
  side : 2*q ≤ 1+y
  side' : 2*r ≤ 1+v
  tri : 2*q*(1-y*t) ≤ 1-y^2 + 4/100000
  tri' : 2*r*(1-v*t) ≤ 1-v^2 + 4/100000

structure Inside (b : Box) (p : Point) : Prop where
  tl : val b.tl ≤ 1+p.t
  th : 1+p.t ≤ val b.th
  yl : val b.yl ≤ p.y
  yh : p.y ≤ val b.yh
  vl : val b.vl ≤ p.v
  vh : p.v ≤ val b.vh
  ql : val b.ql ≤ p.q
  qh : p.q ≤ val b.qh
  rl : val b.rl ≤ p.r
  rh : p.r ≤ val b.rh

def Valid (b : Box) : Prop := ∀ p : Point, Inside b p → Clears p.t p.y p.v p.q p.r

end
end QuantumXY.Refined.Cert
end

section
-- QuantumXY.StarBounds
/-! Integer enclosures for one endpoint. The credit and remaining debt are
ratios of quadratics to an affine denominator. Enclose each ratio directly
by testing the symmetric polar form at (l,l), (l,h) and (h,h). -/
namespace QuantumXY.Refined.Cert

noncomputable section

private lemma floor_bound {x n d : ℕ} (h : x ≤ n/d) :
    val x * (d : ℝ) * 1000000 ≤ (n : ℝ) := by
  have hn := (Nat.mul_le_mul_right d h).trans (Nat.div_mul_le_self n d)
  rw [val_eq]
  have hc : (x : ℝ) * d ≤ (n : ℝ) := by exact_mod_cast hn
  linarith only [hc]

private lemma ceil_bound {x n d : ℕ} (hd : 0 < d) (h : 1 + n/d ≤ x) :
    (n : ℝ) ≤ val x * (d : ℝ) * 1000000 := by
  have hn : n ≤ x*d := by
    have hu := Nat.mul_le_mul_right d h
    rw [add_mul, one_mul, mul_comm (n/d) d] at hu
    have hm := Nat.mod_lt n hd
    have ht := Nat.div_add_mod n d
    omega
  rw [val_eq]
  have hc : (n : ℝ) ≤ (x : ℝ) * d := by exact_mod_cast hn
  linarith only [hc]

private lemma affine_in (f : ℝ → ℝ)
    (aff : ∀ a b t, f ((1-t)*a+t*b) = (1-t)*f a+t*f b)
    {l h y : ℝ} (hl : l ≤ y) (hh : y ≤ h) (u : 0 ≤ f l) (v : 0 ≤ f h) :
    0 ≤ f y := by
  rcases hl.eq_or_lt with rfl | hs
  · exact u
  have hd := sub_pos.mpr (hs.trans_le hh)
  let t := (y-l)/(h-l)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hd.le
  have ht' : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have he : (1-t)*l + t*h = y := by unfold t; field_simp; ring
  rw [← he, aff]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') u) (mul_nonneg ht v)

private lemma quadratic_in (f : ℝ → ℝ → ℝ) (sym : ∀ a b, f a b = f b a)
    (aff : ∀ a b t z, f ((1-t)*a+t*b) z = (1-t)*f a z+t*f b z)
    {l h y : ℝ} (hl : l ≤ y) (hh : y ≤ h)
    (u : 0 ≤ f l l) (v : 0 ≤ f l h) (w : 0 ≤ f h h) : 0 ≤ f y y := by
  have mid' := v
  rw [sym] at mid'
  exact affine_in (fun a ↦ f a y) (fun a b t ↦ aff a b t y) hl hh
    ((sym y l) ▸ affine_in (fun a ↦ f a l) (fun a b t ↦ aff a b t l) hl hh u mid')
    ((sym y h) ▸ affine_in (fun a ↦ f a h) (fun a b t ↦ aff a b t h) hl hh v w)

private lemma lower_bound {l h : ℕ} {y : ℝ} (hl : val l ≤ y) (hh : y ≤ val h) :
    val (lower l h) ≤ scale y := by
  have hy := (val_nonneg l).trans hl
  have hm := mul_le_mul_of_nonneg_left hh (val_nonneg (lower l h))
  have hn := floor_bound (x := lower l h) (n := 3560000*U) (d := U+h) (le_refl _)
  unfold scale
  refine (le_div_iff₀ (by positivity)).mpr ?_
  simp only [val_eq, U, L] at hn hm ⊢
  push_cast at hn
  linarith only [hn,hm]

private lemma center_bound {l h : ℕ} {y : ℝ} (hl : val l ≤ y) (_hh : y ≤ val h) :
    val (mid l h) ≤ center y := by
  have hn := floor_bound (x := mid l h) (n := 29901*U+118901*l) (d := 178000) (le_refl _)
  unfold center B c0 γ L
  refine (le_div_iff₀ (by norm_num)).mpr ?_
  simp only [val_eq, U] at hn hl ⊢
  push_cast at hn
  linarith only [hn,hl]

private lemma center_hi_bound {l h : ℕ} {y : ℝ} (_hl : val l ≤ y) (hh : y ≤ val h) :
    center y ≤ val (midHi l h) := by
  have hn := ceil_bound (x := midHi l h) (n := 29901*U+118901*h)
    (by norm_num : 0 < 178000) (le_refl _)
  unfold center B c0 γ L
  refine (div_le_iff₀ (by norm_num)).mpr ?_
  simp only [val_eq, U] at hn hh ⊢
  push_cast at hn
  linarith only [hn,hh]

private def polar (a b : ℝ) : ℝ :=
  1904688279/8900000000*(1+a)*(1+b) - 822/1000*(1+(a+b)/2) + L

private lemma polar_diag {y : ℝ} (hy : 0 ≤ y) : polar y y = (1+y)*credit y := by
  rw [credit_eq y hy]
  unfold polar
  field_simp
  ring

private lemma credit_at {a b k : ℕ} (hk : 0 < k) (h : k ≤ creditAt a b) :
    0 ≤ polar (val a) (val b) - (1+(val a+val b)/2)*val k := by
  dsimp only [creditAt, Nat.sub_eq, div_eq] at h
  have hd : cMinus a b ≤ cPlus a b := by
    by_contra ht
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge ht), Nat.zero_div] at h
    exact hk.not_ge h
  have hn := floor_bound h
  rw [Nat.cast_sub hd] at hn
  simp only [val_eq, U, cPlus, cMinus, cDen, polar, L, Nat.add_eq, Nat.mul_eq] at hn ⊢
  push_cast at hn
  linarith only [hn]

private lemma credit_bound {l h : ℕ} {y : ℝ} (hl : val l ≤ y) (hh : y ≤ val h) :
    val (creditLo l h) ≤ credit y := by
  have hy := (val_nonneg l).trans hl
  -- The mixed polar value can be negative even though the diagonal is nonnegative.
  rcases Nat.eq_zero_or_pos (creditLo l h) with hz | hp
  · rw [hz, val_zero]
    exact credit_nonneg hy
  have hs : 0 ≤ polar y y - (1+(y+y)/2)*val (creditLo l h) := by
    refine quadratic_in (fun a b ↦ polar a b - (1+(a+b)/2)*val (creditLo l h))
      ?_ ?_ hl hh
      (credit_at hp (min_le_left _ _))
      (credit_at hp ((min_le_right _ _).trans (min_le_left _ _)))
      (credit_at hp ((min_le_right _ _).trans (min_le_right _ _)))
    · intro a b; unfold polar; ring
    · intro a b t z; unfold polar; ring
  rw [polar_diag hy] at hs
  apply le_of_mul_le_mul_left _ (show 0 < 1+y by positivity)
  linarith only [hs]

private lemma debt_at {a b q k : ℕ} (h : debtAt a b q ≤ k) :
    0 ≤ polar (val a) (val b) + (1+(val a+val b)/2)*(val k-1) - 2*L*val q := by
  have hd : 0 < cDen a b := by dsimp only [cDen, U, Nat.mul_eq, Nat.add_eq]; positivity
  dsimp only [debtAt, div_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  have hn := ceil_bound hd h
  have hs (m n : ℕ) : (m : ℝ) - n ≤ ((m-n : ℕ) : ℝ) := by
    rcases le_total n m with hm | hm
    · rw [Nat.cast_sub hm]
    · have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
      exact (sub_nonpos.mpr hmn).trans (Nat.cast_nonneg _)
  have he := (hs _ _).trans hn
  simp only [val_eq, U, cPlus, cMinus, cDen, polar, L, Nat.add_eq, Nat.mul_eq] at he ⊢
  push_cast at he
  linarith only [he]

/-- Upper bound on the price after subtracting the vertex credit. The
offset of one keeps the computation in natural numbers. -/
theorem debt_bound {l h a : ℕ} {y q : ℝ} (hl : val l ≤ y) (hh : y ≤ val h)
    (_hh' : h ≤ U) (ha : q ≤ val a) :
    1 + price y q - credit y ≤ val (debtHi l h a) := by
  have hy := (val_nonneg l).trans hl
  have hs : 0 ≤ polar y y + (1+(y+y)/2)*(val (debtHi l h a)-1) - 2*L*val a := by
    refine quadratic_in (fun u v ↦
      polar u v + (1+(u+v)/2)*(val (debtHi l h a)-1) - 2*L*val a)
      ?_ ?_ hl hh
      (debt_at (le_max_left _ _))
      (debt_at ((le_max_left _ _).trans (le_max_right _ _)))
      (debt_at ((le_max_right _ _).trans (le_max_right _ _)))
    · intro u v; unfold polar; ring
    · intro u v t z; unfold polar; ring
  rw [polar_diag hy] at hs
  have hp : 0 < 1+y := by positivity
  have hq : (1+y)*price y q ≤ 2*L*val a := by
    unfold price
    rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']
    exact mul_le_mul_of_nonneg_left ha (by norm_num [L])
  apply le_of_mul_le_mul_left _ hp
  linarith only [hs,hq]

private lemma cap_upper {a b k t : ℕ} (ha : a ≤ U) (hb : b ≤ U) (ht : t ≤ 2*U)
    (h : capAt a b t ≤ k) :
    0 ≤ (2 - (val a+val b)*(val t-1) + 1/10^12) * val k -
      (1 - val a*val b + 4/100000 + 1/10^12) := by
  have hn : a*b ≤ U*U + 40*U + 1 := by
    have := Nat.mul_le_mul ha hb
    omega
  have hd : (a+b)*t < 2*U*U + (a+b)*U + 1 := by
    have hs : a+b ≤ 2*U := by omega
    have hi := Nat.mul_le_mul_right U hs
    have hj := Nat.mul_le_mul_left (a+b) ht
    rw [show (a+b)*(2*U) = 2*((a+b)*U) by ring] at hj
    omega
  dsimp only [capAt, den, div_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  have he := ceil_bound (Nat.sub_pos_of_lt hd) h
  rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_sub hd.le] at he
  simp only [U, val_eq] at he ⊢
  push_cast at he
  linarith only [he]

private lemma cap_bound {l h t : ℕ} {y q : ℝ} (hl : val l ≤ y) (hh : y ≤ val h)
    (hh' : h ≤ U) (ht : t ≤ 2*U) (hb : 2*q ≤ 1+y)
    (hc : 2*q*(1-y*(val t - 1)) ≤ 1-y^2 + 4/100000) :
    q ≤ val (cap l h t) := by
  have hy := (val_nonneg l).trans hl
  have h₁ := hh.trans ((val_mono hh').trans val_one.le)
  have hl' : l ≤ U := by
    have hu := hl.trans h₁
    rw [val_eq] at hu
    have hv : (l : ℝ) ≤ 1000000 := by linarith only [hu]
    unfold U
    exact_mod_cast hv
  let k := max (capAt l l t) (max (capAt l h t) (capAt h h t))
  dsimp only [cap, Nat.add_eq, div_eq]
  rcases le_total (1 + (U+h)/2) k with h₂ | h₂
  · rw [min_eq_left h₂]
    have hn := ceil_bound (n := U+h) (by norm_num : 0 < 2) (le_refl _)
    simp only [U] at hn ⊢
    rw [val_eq] at hh
    push_cast at hn
    linarith only [hn, hh, hb]
  rw [min_eq_right h₂]
  have hs : 0 ≤ (2 - (y+y)*(val t-1) + 1/10^12) * val k -
      (1-y*y+4/100000+1/10^12) := by
    refine quadratic_in (fun a b ↦ (2 - (a+b)*(val t-1) + 1/10^12) * val k -
      (1-a*b+4/100000+1/10^12)) ?_ ?_ hl hh
      (cap_upper hl' hl' ht (le_max_left _ _))
      (cap_upper hl' hh' ht ((le_max_left _ _).trans (le_max_right _ _)))
      (cap_upper hh' hh' ht ((le_max_right _ _).trans (le_max_right _ _)))
    · intro a b; ring
    · intro a b r z; ring
  have ht' : val t ≤ 2 := (val_mono ht).trans (by norm_num [val_eq, U])
  have hd : 0 < 2 - (y+y)*(val t-1) + 1/10^12 := by
    linarith only [mul_le_mul_of_nonneg_left ht' hy, h₁]
  apply le_of_mul_le_mul_left _ hd
  linarith only [hs,hc,hb,h₁]

/-- Every dual endpoint in the closed interval satisfies these five
bounds. The last bound allows the triangle error of the finite algorithm. -/
theorem star_bounds {l h t : ℕ} {y q : ℝ} (hl : val l ≤ y) (hh : y ≤ val h)
    (hh' : h ≤ U) (ht : t ≤ 2*U) (_hq : 0 ≤ q) (hb : 2*q ≤ 1+y)
    (hc : 2*q*(1-y*(val t - 1)) ≤ 1-y^2 + 4/100000) :
    val (lower l h) ≤ scale y ∧
    val (mid l h) ≤ center y ∧ center y ≤ val (midHi l h) ∧
    val (creditLo l h) ≤ credit y ∧ q ≤ val (cap l h t) :=
  ⟨lower_bound hl hh, center_bound hl hh, center_hi_bound hl hh,
    credit_bound hl hh, cap_bound hl hh hh' ht hb hc⟩

end
end QuantumXY.Refined.Cert
end

section
-- QuantumXY.PhaseBounds
/-! Integer lower bounds for the two phase functions on a cell. Endpoints
encode 1+t in units of 1/U. The absolute bound is even and increasing in
|t|. For the signed bound the same supporting line is used at both endpoints
of the positive part of the interval. -/

namespace QuantumXY.Refined.Cert

noncomputable section

private lemma floor_val (n d : ℕ) (hd : 0 < d) :
    val (n / d) ≤ (n : ℝ) / d / U := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (le_div_iff₀ (by positivity : 0 < (d : ℝ))).mpr
  exact_mod_cast Nat.div_mul_le_self n d

private lemma val_sub {n m : ℕ} (h : m ≤ n) : val (n-m) = val n - val m := by
  rw [val, val, val, Nat.cast_sub h, sub_div]

private lemma ph_le {l h : ℕ} {t : ℝ} (hl : val l ≤ 1+t) (hh : 1+t ≤ val h) :
    val (ph l h) ≤ curve t := by
  have ha : val (l-U) ≤ |t| := by
    rcases le_total U l with hp | hp
    · rw [val_sub hp, val_one]
      exact (by linarith : val l - 1 ≤ t).trans (le_abs_self _)
    · rw [Nat.sub_eq_zero_of_le hp, val_zero]
      exact abs_nonneg _
  have hb : val (U-h) ≤ |t| := by
    rcases le_total h U with hp | hp
    · rw [val_sub hp, val_one]
      exact (by linarith : 1 - val h ≤ -t).trans (neg_le_abs _)
    · rw [Nat.sub_eq_zero_of_le hp, val_zero]
      exact abs_nonneg _
  have hx : val (max (l-U) (U-h)) ≤ |t| := by
    rcases le_total (l-U) (U-h) with hp | hp
    · rw [max_eq_right hp]
      exact hb
    · rw [max_eq_left hp]
      exact ha
  unfold ph
  dsimp only
  generalize max (l-U) (U-h) = y at hx ⊢
  refine (floor_val _ _ (by norm_num [U])).trans ?_
  have h2 := pow_le_pow_left₀ (val_nonneg y) hx 2
  have h4 := pow_le_pow_left₀ (val_nonneg y) hx 4
  have h6 := pow_le_pow_left₀ (val_nonneg y) hx 6
  have h8 := pow_le_pow_left₀ (val_nonneg y) hx 8
  have h10 := pow_le_pow_left₀ (val_nonneg y) hx 10
  rw [Even.pow_abs (by decide : Even 2)] at h2
  rw [Even.pow_abs (by decide : Even 4)] at h4
  rw [Even.pow_abs (by decide : Even 6)] at h6
  rw [Even.pow_abs (by decide : Even 8)] at h8
  rw [Even.pow_abs (by decide : Even 10)] at h10
  norm_num [curve, val_eq, U] at h2 h4 h6 h8 h10 ⊢
  linarith only [h2, h4, h6, h8, h10]

private lemma tangent_pow (n : ℕ) {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) :
    r^n * (((n : ℝ)+1)*x - n*r) ≤ x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 ≤ (x-r)*(x^(n+1)-r^(n+1)) := by
      rcases le_total r x with h | h
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hr h _))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (pow_le_pow_left₀ hx h _))
    push_cast
    rw [pow_succ x (n+1)]
    rw [pow_succ r n] at h ⊢
    linarith only [h, mul_le_mul_of_nonneg_left ih hr]

private def support (r t : ℝ) : ℝ :=
  1 - α*(1+t) + ∑ k ∈ Finset.range 8,
    31415926/40000000 * coeff k * (r^(2*k)*((2*(k : ℝ)+1)*t - 2*k*r))

private lemma support_le {F : ℝ → ℝ} (hf : Phase F) {r t : ℝ} (hr : 0 ≤ r)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : support r t ≤ excess F t := by
  have h := hf.series t (by linarith) ht'
  have hle : F t ≤ t := by
    have hu := hf.series 1 (by norm_num) le_rfl
    simp only [one_pow, mul_one, hf.one] at hu
    have hmul := hu.mul_right t
    rw [one_mul] at hmul
    refine hasSum_le (fun k => ?_) h hmul
    have hc := coeff_pos k
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pow_succ]
    exact mul_le_of_le_one_left ht (pow_le_one₀ ht ht')
  unfold support excess
  rw [min_eq_left hle, show 1 + F t - α*(1+t) = 1 - α*(1+t) + F t by ring]
  apply add_le_add_right
  have hp : (31415926 : ℝ)/40000000 ≤ Real.pi/4 := by linarith [Real.pi_gt_d20]
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (sum_le_hasSum _ ?_ h)
  · have hc := coeff_pos k
    have hm := tangent_pow (2*k) ht hr
    push_cast at hm
    exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 31415926/40000000*coeff k)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hc.le) (by positivity))
  · intro k _
    have hc := coeff_pos k
    positivity

private def slope (r : ℕ) : ℝ :=
  333544 * ((slopeNum r : ℝ) - 627400769536000*U^14) / (100000*671088640000000*U^14)

private def intercept (r : ℕ) : ℝ :=
  333544 * (43687870464000*(U : ℝ)^15 - dropNum r) / (100000*671088640000000*U^15)

set_option maxHeartbeats 1500000 in
private lemma line_eq (r : ℕ) (x : ℝ) :
    J*θ*support (val r) x = intercept r + slope r*x := by
  norm_num [J, c, θ, δ, support, α, val_eq, Finset.sum_range_succ, coeff,
    intercept, slope, dropNum, slopeNum, U]
  ring

private lemma endpoint_le (r x : ℕ) :
    val (endpoint r x) ≤ max 0 (intercept r + slope r * val x) := by
  dsimp only [endpoint, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.pow_eq, div_eq]
  rcases le_total (43687870464000*U^15 + slopeNum r*x)
    (dropNum r + 627400769536000*U^14*x) with h | h
  · rw [Nat.sub_eq_zero_of_le h, mul_zero, Nat.zero_div, val_zero]
    exact le_max_left _ _
  refine (floor_val _ _ (by norm_num [U])).trans (le_trans ?_ (le_max_right _ _))
  rw [Nat.cast_mul, Nat.cast_sub h]
  norm_num [intercept, slope, val_eq, U]
  exact le_of_eq (by ring)

private lemma positive_le {a b : ℕ} {t : ℝ} (ha : val a ≤ t) (hb : t ≤ val b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    val (positive a b) ≤ J*θ*excess signedMoment t := by
  let r := max a (min 616400 b)
  have hc : 0 ≤ J*θ := by norm_num [J, c, θ, δ]
  have he := mul_le_mul_of_nonneg_left (support_le signed_phase (val_nonneg r) ht ht') hc
  rw [line_eq] at he
  have hn := mul_nonneg hc (excess_nonneg signed_phase (by linarith : -1 ≤ t) ht')
  rcases le_total 0 (slope r) with hm | hm
  · refine (val_mono (min_le_left (endpoint r a) (endpoint r b))).trans
      ((endpoint_le r a).trans (max_le hn ?_))
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha hm)).trans he
  · refine (val_mono (min_le_right (endpoint r a) (endpoint r b))).trans
      ((endpoint_le r b).trans (max_le hn ?_))
    exact (add_le_add le_rfl (mul_le_mul_of_nonpos_left hb hm)).trans he

private lemma negative_le {l : ℕ} {t : ℝ} (hl : val l ≤ 1+t)
    (ht : -1 ≤ t) (ht' : t ≤ 0) :
    val (negative l) ≤ J*θ*excess signedMoment t := by
  unfold negative
  refine (floor_val _ _ (by norm_num)).trans ?_
  unfold excess
  rw [min_eq_right (negative_phase signed_phase ht ht')]
  norm_num [J, c, θ, δ, α, val_eq, U] at hl ⊢
  linarith only [hl]

/-- Both integer phase bounds hold everywhere on a closed cell, including
the zero crossing and the limiting correlations ±1. -/
theorem phase_bounds {l h : ℕ} {t : ℝ} (hl : val l ≤ 1+t) (hh : 1+t ≤ val h)
    (hh' : h ≤ 2*U) :
    val (ph l h) ≤ curve t ∧ val (ex l h) ≤ J*θ*excess signedMoment t := by
  refine ⟨ph_le hl hh, ?_⟩
  have ht : -1 ≤ t := by linarith only [hl, val_nonneg l]
  have ht' : t ≤ 1 := by
    have hu := val_mono hh'
    norm_num [val_eq, U] at hu hh
    linarith
  dsimp only [ex, Nat.sub_eq]
  by_cases hn : h ≤ U
  · rw [if_pos hn]
    exact negative_le hl ht (by linarith only [hh, val_mono hn, val_one])
  rw [if_neg hn]
  have hb : t ≤ val (h-U) := by
    rw [val_sub (le_of_not_ge hn), val_one]
    linarith only [hh]
  by_cases hp : U ≤ l
  · rw [if_pos hp]
    have ha : val (l-U) ≤ t := by
      rw [val_sub hp, val_one]
      linarith only [hl]
    exact positive_le ha hb ((val_nonneg _).trans ha) ht'
  rw [if_neg hp, Nat.sub_eq_zero_of_le (le_of_not_ge hp)]
  rcases le_total t 0 with hz | hz
  · exact (val_mono (min_le_left _ _)).trans (negative_le hl ht hz)
  · exact (val_mono (min_le_right _ _)).trans (positive_le (by rwa [val_zero]) hb hz ht')

end
end QuantumXY.Refined.Cert
end

section
-- QuantumXY.CertUnits
namespace QuantumXY.Refined.Cert
noncomputable def val2 (n : ℕ) : ℝ := (n : ℝ) / 1000000000000
end QuantumXY.Refined.Cert
end

section
-- QuantumXY.ScoreBounds
/-! Lower bounds on the selected score and the singlet contribution.
The certificate may choose any one of the 270 bids, independently on each box.
When an endpoint's per-profile unit cost is negative, dividing by the upper
probability bound preserves the credit. -/
namespace QuantumXY.Refined.Cert

noncomputable section

private lemma floor_le (n d : ℕ) : ((n/d : ℕ) : ℝ) * d ≤ (n : ℝ) := by
  exact_mod_cast Nat.div_mul_le_self n d

private lemma le_ceil (n d : ℕ) (hd : 0 < d) :
    (n : ℝ) ≤ ((1+n/d : ℕ) : ℝ) * d := by
  have hn : n ≤ (1+n/d)*d := by
    rw [add_mul, one_mul, mul_comm (n/d) d]
    have := Nat.mod_lt n hd
    have := Nat.div_add_mod n d
    omega
  exact_mod_cast hn

private lemma val_pos {u : ℕ} (h : 0 < u) : 0 < val u := by
  rw [val_eq]
  positivity

private lemma slk_eq {k : ℕ} (hk : k ≤ 269) :
    (slk k : ℝ) = 2 * (dk k : ℝ) * 9349 - 10000 * (k : ℝ)^2 := by
  have hsub : 10000*(k*k) ≤ 2*dk k*9349 := by
    dsimp only [dk, Nat.add_eq, Nat.mul_eq]
    have : k*k ≤ 269*269 := Nat.mul_le_mul hk hk
    omega
  dsimp only [slk, Nat.sub_eq, Nat.mul_eq]
  rw [Nat.cast_sub hsub]
  push_cast
  ring

private lemma unitCost_bound {k u a yh : ℕ} {q y : ℝ}
    (hk : k < 270) (hu : 0 < u) (hq : val u ≤ q) (hqa : q ≤ val a) (hy : y ≤ val yh) :
    unitCost (lossK ⟨k, hk⟩) y / q ≤ val (cPos k yh u) - val (cNeg k yh a) := by
  have hk' : k ≤ 269 := by omega
  have hq0 : 0 < q := (val_pos hu).trans_le hq
  have hd0 : 0 < dk k := by dsimp only [dk, Nat.add_eq]; omega
  have hdR : (0 : ℝ) < dk k := by exact_mod_cast hd0
  have hU0 : (0 : ℝ) < U := by unfold U; positivity
  have hsl : 0 ≤ (slk k : ℝ) := Nat.cast_nonneg _
  have huc : 20000 * (dk k : ℝ) * U * unitCost (lossK ⟨k, hk⟩) y =
      (slk k : ℝ) * (y * U) + 10000 * U * (k : ℝ)^2 - (mk k : ℝ) := by
    have hdk : (dk k : ℝ) ≠ 0 := hdR.ne'
    unfold unitCost α lossK mk
    rw [slk_eq hk']
    dsimp only [dk, Nat.add_eq, Nat.mul_eq] at hdk ⊢
    push_cast at hdk ⊢
    field_simp
    ring
  have hpy : 20000 * (dk k : ℝ) * U * unitCost (lossK ⟨k, hk⟩) y ≤
      (slk k * yh + 10000 * U * k*k : ℕ) - (mk k : ℝ) := by
    rw [huc]
    have hy' : y * U ≤ (yh : ℝ) := by
      simp only [val_eq, U] at hy ⊢
      push_cast
      linarith only [hy]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hy' hsl]
  dsimp only [cPos, cNeg, div_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  by_cases hcmp : mk k ≤ slk k * yh + 10000 * U * k*k
  · rw [if_pos hcmp, if_pos hcmp, val_zero, sub_zero]
    refine (div_le_iff₀ hq0).mpr ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (val_nonneg _))
    have hc := le_ceil (U * (slk k * yh + 10000 * U * k*k - mk k)) (20000 * dk k * u)
      (by positivity)
    change ((U * (slk k * yh + 10000 * U * k*k - mk k) : ℕ) : ℝ) ≤ _ at hc
    rw [Nat.cast_mul, Nat.cast_sub hcmp] at hc
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 20000 * (dk k : ℝ) * U by positivity)
    simp only [val_eq, U] at hc hpy ⊢
    push_cast at hc hpy ⊢
    linarith only [hc, hpy]
  · rw [if_neg hcmp, if_neg hcmp, val_zero, zero_sub]
    have hcmp' : slk k * yh + 10000 * U * k*k ≤ mk k := le_of_not_ge hcmp
    have hf := floor_le (U * (mk k - (slk k * yh + 10000 * U * k*k))) (20000 * dk k * a)
    rw [Nat.cast_mul U (mk k - (slk k * yh + 10000 * U * k*k)), Nat.cast_sub hcmp'] at hf
    refine (div_le_iff₀ hq0).mpr ?_
    have hneg : -val (U * (mk k - (slk k * yh + 10000 * U * k*k)) / (20000 * dk k * a)) ≤ 0 :=
      neg_nonpos.mpr (val_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonpos_left hqa hneg)
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 20000 * (dk k : ℝ) * U by positivity)
    simp only [val_eq, U] at hf hpy ⊢
    push_cast at hf hpy ⊢
    linarith only [hf, hpy]

theorem bonus_bound {t : ℝ} {l h p : ℕ} (k : ℕ)
    (hl : val l ≤ 1+t) (hh : 1+t ≤ val h) (hh' : h ≤ 2*U) (hp : val p ≤ curve t) :
    val (p + bonus l h k) ≤ curve t +
      7/10 * (2*(k:ℝ)^2/(1000000+(k:ℝ)^2)) * (1-t^2) := by
  let r := max (U-l) (h-U)
  have hr : r ≤ U := by unfold r; omega
  have ha : U ≤ l+r := by unfold r; omega
  have hb : h ≤ U+r := by unfold r; omega
  have hv : t^2 ≤ (val r)^2 := by
    have hu := val_mono ha
    have hw := val_mono hb
    simp only [val_eq, U, Nat.cast_add] at hl hh hu hw ⊢
    norm_num at hu hw
    exact sq_le_sq' (by linarith only [hu,hl]) (by linarith only [hw,hh])
  have hf := floor_le (7*(2*k*k)*(U*U-r*r)) (10*dk k*U)
  change ((bonus l h k:ℕ):ℝ) * _ ≤ _ at hf
  simp only [Nat.cast_mul, Nat.cast_sub (Nat.mul_le_mul hr hr)] at hf
  have he : val (bonus l h k) ≤
      7/10 * (2*(k:ℝ)^2/(1000000+(k:ℝ)^2)) * (1-(val r)^2) := by
    simp only [val_eq, dk, U, Nat.add_eq, Nat.mul_eq] at hf ⊢
    push_cast at hf
    field_simp
    linarith only [hf]
  rw [show val (p + bonus l h k) = val p + val (bonus l h k) by
    simp only [val_eq,Nat.cast_add,add_div]]
  exact add_le_add hp (he.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hv _) (by positivity)))

/-- A single menu choice gives a lower bound for the best score throughout the box. -/
theorem gain_le_score {t q r y v : ℝ} {p l u a yh w b vh k : ℕ}
    (ht : val l ≤ 1+t) (hq : val u ≤ q) (hqa : q ≤ val a)
    (hr : val w ≤ r) (hrb : r ≤ val b)
    (hy : y ≤ val yh) (hv : v ≤ val vh) (hp : val p ≤ curve t +
      7/10 * (2*(k:ℝ)^2/(1000000+(k:ℝ)^2)) * (1-t^2)) :
    val (gain p l u a yh w b vh k) ≤ score t q r y v := by
  have hs := score_nonneg t q r y v
  unfold gain
  split
  · rw [val_zero]
    exact hs
  next h =>
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h
    have hk : k < 270 := by omega
    have hk' : k ≤ 269 := by omega
    let j : Fin 270 := ⟨k, hk⟩
    have h₁ := unitCost_bound hk (by omega : 0 < u) hq hqa hy
    have h₂ := unitCost_bound hk (by omega : 0 < w) hr hrb hv
    have hd0 : 0 < dk k := by dsimp only [dk, Nat.add_eq]; omega
    have hdR : (0 : ℝ) < dk k := by exact_mod_cast hd0
    have hU0 : (0 : ℝ) < U := by unfold U; positivity
    have hdk : (dk k : ℝ) ≠ 0 := hdR.ne'
    have h₃ : ((slk k : ℝ) * val l + 20000 * (k : ℝ)^2 - 20000 * (dk k : ℝ)) /
        (10000 * (dk k : ℝ)) ≤ 2 * unitCost (lossK j) t := by
      have hsl : 0 ≤ (slk k : ℝ) := Nat.cast_nonneg _
      have hlin := mul_le_mul_of_nonneg_left ht hsl
      apply (div_le_iff₀ (by positivity : 0 < 10000 * (dk k : ℝ))).mpr
      unfold unitCost α lossK j
      rw [slk_eq hk'] at hlin ⊢
      dsimp only [dk, Nat.add_eq, Nat.mul_eq] at hdk hlin ⊢
      push_cast at hdk hlin ⊢
      field_simp
      linarith only [hlin]
    have hbid : bid j t q r y v ≤ score t q r y v := bid_le j t q r y v
    have hlow : boostK j * val p - lossK j * ((val (cPos k yh u) - val (cNeg k yh a)) +
        (val (cPos k vh w) - val (cNeg k vh b)) -
        ((slk k : ℝ) * val l + 20000 * (k : ℝ)^2 - 20000 * (dk k : ℝ)) /
        (10000 * (dk k : ℝ))) ≤ score t q r y v := by
      refine le_trans ?_ hbid
      have hrew : bid j t q r y v = boostK j * (curve t + 7/10 * lossK j * (1-t^2)) -
          lossK j * (unitCost (lossK j) y / q + unitCost (lossK j) v / r -
            2 * unitCost (lossK j) t) := by
        unfold bid charge; ring
      rw [hrew]
      exact sub_le_sub (mul_le_mul_of_nonneg_left hp (boostK_bounds j).1)
        (mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add h₁ h₂) h₃) (lossK_bounds j).1)
    dsimp only
    let n := 20000000*k*dk k*p +
      2*k*k*(10000*dk k*(cNeg k yh a + cNeg k vh b) + slk k * l + 20000*U*k*k)
    let m := 2*k*k*(10000*dk k*(cPos k yh u + cPos k vh w) + 20000*dk k*U)
    let den := 10000*dk k*dk k
    change val ((n - m) / den) ≤ score t q r y v
    rcases le_total m n with hmn | hmn
    · have hf := floor_le (n - m) den
      rw [Nat.cast_sub hmn] at hf
      refine le_trans ?_ hlow
      have hden_eq : (dk k : ℝ) = 1000000 + (k : ℝ)^2 := by dsimp only [dk, Nat.add_eq, Nat.mul_eq]; push_cast; ring
      have hboost : boostK j = 2000*(k : ℝ)/(dk k : ℝ) := by
        unfold boostK j; rw [hden_eq]
      have hloss : lossK j = 2*(k : ℝ)^2/(dk k : ℝ) := by
        unfold lossK j; rw [hden_eq]
      rw [hboost, hloss]
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 10000 * (dk k : ℝ)^2 * 1000000 by positivity)
      have hprod : 10000 * (dk k : ℝ)^2 * 1000000 *
          (2000*(k : ℝ)/(dk k : ℝ) * val p -
            2*(k : ℝ)^2/(dk k : ℝ) * ((val (cPos k yh u) - val (cNeg k yh a)) +
              (val (cPos k vh w) - val (cNeg k vh b)) -
              ((slk k : ℝ) * val l + 20000 * (k : ℝ)^2 - 20000 * (dk k : ℝ)) /
              (10000 * (dk k : ℝ)))) = (n : ℝ) - (m : ℝ) := by
        simp only [n, m, val_eq, U]
        push_cast
        field_simp [hdk]
        ring
      rw [hprod]
      generalize (n - m) / den = sc at hf ⊢
      simp only [den, val_eq] at hf ⊢
      push_cast at hf
      linarith only [hf]
    · rw [Nat.sub_eq_zero_of_le hmn, Nat.zero_div, val_zero]
      exact hs

theorem spec_bound (sc : ℕ) : val2 (specLo sc) ≤ 401024/250000 * val sc + 280/1000 := by
  have hm := floor_le (401024*U*sc) 250000
  simp only [specLo, U, val2, val_eq, Nat.cast_add, Nat.cast_mul, Nat.add_eq, Nat.mul_eq, div_eq] at hm ⊢
  push_cast at hm
  linarith only [hm]

end
end QuantumXY.Refined.Cert
end

section
-- QuantumXY.TiltPot
/-! The symmetric share contributes once at z = 0 and twice at z = 1.
The second copy reduces the coefficient of z in the triplet test. -/
namespace QuantumXY.Refined.Cert

theorem pot_bounds {t q r y v a b z : ℝ} {e p sc : ℕ}
    (he : val e ≤ J*θ*excess signedMoment t) (hp : val p ≤ tiltShare t a b q r)
    (hs : val sc ≤ score t q r y v) (hz : 0 ≤ z) :
    val2 (U*e + cutLo p sc) + val2 (cutLo p sc)*z ≤ pot t a b q r (score t q r y v) z ∧
    val2 (specLo sc) ≤ S (score t q r y v) := by
  have hc := mul_le_mul hp hs (val_nonneg _) ((val_nonneg _).trans hp)
  constructor
  · have hm : ((562976*p*sc/500000 : ℕ) : ℝ) * 500000 ≤ ((562976*p*sc : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (562976*p*sc) 500000
    have hu : val2 (cutLo p sc) ≤ J*(1-ρ)*tiltShare t a b q r * score t q r y v/2 := by
      simp only [cutLo, Nat.mul_eq, div_eq, val2, val_eq, J, c, ρ] at hc ⊢
      push_cast at hm
      linarith only [hm, hc]
    have h := mul_le_mul_of_nonneg_right hu hz
    unfold pot
    have hadd : val2 (U*e + cutLo p sc) = val e + val2 (cutLo p sc) := by
      simp only [val_eq, val2, U, Nat.cast_add, Nat.cast_mul]
      push_cast
      ring
    rw [hadd]
    linarith only [hu, h, he]
  · refine (spec_bound sc).trans ?_
    unfold S J c c0 ρ
    linarith only [hs]

end QuantumXY.Refined.Cert
end

section
-- QuantumXY.TripletPay
/-! Natural-number tests for supporting planes at the three corners of the
triangle 0 ≤ ω ≤ z ≤ 1. Each endpoint can use its own signed shift and
projection weight. -/
namespace QuantumXY.Refined.Cert

noncomputable section

def val3 (n : ℕ) : ℝ := (n : ℝ)/1000000000000000000

structure Fits (b : Tile) (y q : ℝ) : Prop where
  lo : val b.u ≤ q
  hi : q ≤ val b.a
  d : val b.d ≤ scale y
  x : val b.x ≤ center y
  X : center y ≤ val b.X
  one : q ≤ 1
  hy : 0 ≤ y

def Tile.bill (b : Tile) (q : ℝ) : ℝ := 2*(val b.f-val b.n)*val b.d*q

def Tile.projected (b : Tile) (y q : ℝ) : ℝ :=
  val b.d*val b.l*(q+center y-(val b.f-val b.n))^2/2

def ProjectRow (b : Tile) (y q x z V : ℝ) : Prop :=
  val3 b.cost + b.bill q*x + val3 b.neg*z + val3 b.risk*(1-z) + scale y*V ≥
    val3 b.pos*z + b.projected y q*((1+z-2*x)/2)

private lemma lambda_lt {l : ℕ} (hl : l < U) : val l < 1 := by
  rw [val_eq, div_lt_iff₀ (by norm_num), one_mul]
  change l < 1000000 at hl
  exact_mod_cast hl

private lemma bonus_floor (d l x : ℕ) :
    val3 (d*l*x^2/(2*U)) ≤ val d*val l*(val x)^2/2 := by
  have h := (Nat.cast_le (α := ℝ)).mpr (Nat.div_mul_le_self (d*l*x^2) (2*U))
  simp only [val3, val_eq, U] at h ⊢
  push_cast at h ⊢
  linarith only [h]

private lemma round_up (n d : ℕ) (hd : 0 < d) : n ≤ (1+n/d)*d := by
  have hm := Nat.mod_lt n hd
  have hs := Nat.div_add_mod n d
  rw [add_mul, one_mul, mul_comm (n/d)]
  omega

private lemma risk_ceil (d l x : ℕ) (hl : l < U) :
    val d*(val l/(1-val l))*(val x)^2/4 ≤ val3 (1+d*l*x^2/(4*(U-l))) := by
  have hp := sub_pos.mpr (lambda_lt hl)
  have hc := (Nat.cast_le (α := ℝ)).mpr
    (round_up (d*l*x^2) (4*(U-l)) (by have := Nat.sub_pos_of_lt hl; positivity))
  simp only [Nat.cast_mul, Nat.cast_sub hl.le] at hc
  apply le_of_mul_le_mul_right _ hp
  rw [div_mul_eq_mul_div, mul_assoc (val d * _), mul_comm ((val x)^2),
    ← mul_assoc, mul_assoc (val d), div_mul_cancel₀ _ hp.ne']
  simp only [val_eq, val3, U] at hc ⊢
  push_cast at hc ⊢
  linarith only [hc]

lemma Fits.bonus_le {b : Tile} {y q : ℝ} (hb : Fits b y q) :
    val3 b.bonus ≤ b.projected y q := by
  unfold Tile.projected
  refine (bonus_floor b.d b.l _).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (val_nonneg _) (val_nonneg _))) (by norm_num))
  dsimp only [Nat.sub_eq, Nat.add_eq]
  by_cases hf : b.f ≤ b.u+b.x+b.n
  · apply pow_le_pow_left₀ (val_nonneg _) _ 2
    have hu := hb.lo
    have hx := hb.x
    simp only [val_eq] at hu hx ⊢
    rw [Nat.cast_sub hf, Nat.cast_add, Nat.cast_add]
    linarith only [hu, hx]
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge hf), val_zero]
  simpa using sq_nonneg (q+center y-(val b.f-val b.n))

private lemma Fits.price_gap {b : Tile} {y q : ℝ} (hb : Fits b y q) :
    val b.d*(val b.a-q)/2 ≤ price y (val b.a) - price y q := by
  calc
    _ ≤ scale y*(val b.a-q)/2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb.d (sub_nonneg.mpr hb.hi)) (by norm_num)
    _ = _ := by unfold scale price; ring

lemma Fits.price_mono {b : Tile} {y q : ℝ} (hb : Fits b y q) :
    price y q ≤ price y (val b.a) := by
  apply sub_nonneg.mp
  exact le_trans (div_nonneg (mul_nonneg (val_nonneg _) (sub_nonneg.mpr hb.hi))
    (by norm_num)) hb.price_gap

private lemma capped_square {d l e t g : ℝ} (hd : 0 ≤ d) (hl : 0 ≤ l)
    (he : 0 ≤ e) (hg : 0 ≤ g) (hs : 2*l*e ≤ 1) (ht : e ≤ t+g) :
    d*l*e^2/2 ≤ d*l*t^2/2+d*g/2 := by
  have h : l*e^2 ≤ l*t^2+g := by
    linarith only [mul_le_mul_of_nonneg_right hs hg,
      mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*l*e by positivity),
      mul_nonneg hl (sq_nonneg (e-t))]
  linarith only [mul_le_mul_of_nonneg_left h hd]

/-- At the upper endpoint the potential overestimate of the projected
term is absorbed by the change in price. -/
lemma Fits.capBonus_le {b : Tile} {y q : ℝ} (hb : Fits b y q) :
    val3 b.capBonus ≤ b.projected y q + (price y (val b.a) - price y q) := by
  simp only [Tile.capBonus, Nat.mul_eq, Nat.sub_eq, Nat.add_eq]
  split
  · rename_i h
    have hs : 2*val b.l*val (b.a+b.x+b.n-b.f) ≤ 1 := by
      have hc := (Nat.cast_le (α := ℝ)).mpr h
      simp only [Nat.cast_mul, Nat.cast_ofNat] at hc
      norm_num [val_eq, U] at hc ⊢
      linarith only [hc]
    refine (bonus_floor b.d b.l _).trans ?_
    unfold Tile.projected
    by_cases hf : b.f ≤ b.a+b.x+b.n
    · refine le_trans (capped_square (val_nonneg _) (val_nonneg _) (val_nonneg _)
        (sub_nonneg.mpr hb.hi) hs ?_) (add_le_add le_rfl hb.price_gap)
      have hx := hb.x
      simp only [val_eq] at hx ⊢
      rw [Nat.cast_sub hf, Nat.cast_add, Nat.cast_add]
      linarith only [hx]
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge hf), val_zero]
    have hd := val_nonneg b.d
    have hl := val_nonneg b.l
    have hp := sub_nonneg.mpr hb.price_mono
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div]
    exact add_nonneg (by positivity) hp
  · exact hb.bonus_le.trans (le_add_of_nonneg_right (sub_nonneg.mpr hb.price_mono))

private lemma Fits.risk_ge {b : Tile} {y q : ℝ} (hb : Fits b y q) (hl : b.l < U) :
    val b.d*(val b.l/(1-val b.l))*(1-q)^2/4 ≤ val3 b.risk := by
  have hu : b.u ≤ U := by
    have h := hb.lo.trans hb.one
    rw [val_eq] at h
    change b.u ≤ 1000000
    have hc : (b.u : ℝ) ≤ 1000000 := by linarith only [h]
    exact_mod_cast hc
  have hh : 1-q ≤ val (U-b.u) := by
    have h := hb.lo
    rw [val_eq] at h
    rw [val_eq, Nat.cast_sub hu]
    norm_num [U]
    linarith only [h]
  refine le_trans ?_ (risk_ceil b.d b.l _ hl)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr hb.one) hh 2)
    (mul_nonneg (val_nonneg _) (div_nonneg (val_nonneg _) (sub_pos.mpr (lambda_lt hl)).le)))
    (by norm_num)

private lemma Fits.shift_le {b : Tile} {y q : ℝ} (hb : Fits b y q) :
    val3 b.pos - val3 b.neg ≤ 2*(val b.f-val b.n)*val b.d*center y := by
  have hp := mul_le_mul_of_nonneg_left hb.x (mul_nonneg (val_nonneg b.d) (val_nonneg b.f))
  have hn := mul_le_mul_of_nonneg_left hb.X (mul_nonneg (val_nonneg b.d) (val_nonneg b.n))
  simp only [Tile.pos, Tile.neg, Nat.mul_eq, val3, val_eq] at hp hn ⊢
  push_cast
  linarith only [hp, hn]

private lemma Tile.cost_ge (b : Tile) :
    val b.d*(val b.f-val b.n)^2 ≤ val3 b.cost := by
  have hh := mul_nonneg (val_nonneg b.d) (mul_nonneg (val_nonneg b.f) (val_nonneg b.n))
  simp only [Tile.cost, Nat.mul_eq, Nat.add_eq, val3, val_eq] at hh ⊢
  push_cast
  linarith only [hh]

private lemma Fits.bill_bounds {b : Tile} {y q : ℝ} (hb : Fits b y q) :
    2*(val3 b.least-val3 b.most) ≤ b.bill q ∧ b.bill q ≤ 2*(val3 b.up-val3 b.dn) := by
  have hp := mul_nonneg (val_nonneg b.d) (val_nonneg b.f)
  have hn := mul_nonneg (val_nonneg b.d) (val_nonneg b.n)
  have h₁ := mul_le_mul_of_nonneg_left hb.lo hp
  have h₂ := mul_le_mul_of_nonneg_left hb.hi hp
  have h₃ := mul_le_mul_of_nonneg_left hb.lo hn
  have h₄ := mul_le_mul_of_nonneg_left hb.hi hn
  simp only [Tile.bill, Tile.least, Tile.most, Tile.up, Tile.dn, Nat.mul_eq, val3, val_eq] at h₁ h₂ h₃ h₄ ⊢
  push_cast
  constructor
  · linarith only [h₁, h₄]
  · linarith only [h₂, h₃]

/-- Every tile gives a conservative affine estimate for the projected
variance and encloses the coefficient of the signed XY correlation. -/
theorem Fits.project {b : Tile} {y q x z V : ℝ} (hb : Fits b y q) (hl : b.l < U)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (_hx : 2*x ≤ 1+z) (hv : Project y q x z V) :
    2*(val3 b.least-val3 b.most) ≤ b.bill q ∧ b.bill q ≤ 2*(val3 b.up-val3 b.dn) ∧
      ProjectRow b y q x z V := by
  refine ⟨hb.bill_bounds.1, hb.bill_bounds.2, ?_⟩
  have hV : 0 ≤ V := by simpa using hv 0 0 le_rfl zero_lt_one
  have hp := (mul_le_mul_of_nonneg_left
    (hv (val b.f-val b.n) (val b.l) (val_nonneg _) (lambda_lt hl)) (val_nonneg b.d)).trans
    (mul_le_mul_of_nonneg_right hb.d hV)
  have hs := mul_le_mul_of_nonneg_right hb.shift_le hz
  have hr := mul_le_mul_of_nonneg_right (hb.risk_ge hl) (sub_nonneg.mpr hz1)
  unfold ProjectRow Tile.bill Tile.projected
  linarith only [hp, hs, hr, b.cost_ge]

end
end QuantumXY.Refined.Cert
end

section
-- QuantumXY.TripletSound
/-! The three inequalities at the corners of the (z, singlet) triangle
combine the two triplet projections into a bound for one physical edge. -/
noncomputable section
namespace QuantumXY.Refined.Cert

private lemma triangle_sum {b f r a j d w s h x z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hx : 2*x ≤ 1+z) (hb : 0 ≤ b+j)
    (h0 : b/2 + f+r ≤ w+h) (h1 : d+f ≤ w+a+j) (h2 : d+f+b ≤ w+s+a) :
    d*z + f + b*x + r*(1-z) ≤
      w + h*(1-z) + s*singlet x z + a*z + j*((1+z-2*x)/2) := by
  obtain ⟨hl,hu,he⟩ := singlet_bounds hx
  rw [max_eq_left hz] at hu
  linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hz1),
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hu), mul_le_mul_of_nonneg_left h2 hl,
    mul_le_mul_of_nonneg_left he hb]

private lemma scaled {n m : ℕ} (h : n ≤ m) : val3 n ≤ val3 m :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

private lemma vadd (n m : ℕ) : val3 (n+m) = val3 n + val3 m := by
  unfold val3
  rw [Nat.cast_add, add_div]

private lemma vdouble (n : ℕ) : val3 (2*n) = 2*val3 n := by
  rw [two_mul, vadd, two_mul]

private lemma vunit (n : ℕ) : val3 (n*U) = val2 n := by
  simp only [val3, val2, Nat.cast_mul, U]
  push_cast
  ring

theorem triplet_sound {b g : Tile} {D W S Z : ℕ} {y v q r x z V Y : ℝ}
    (hb : Fits b y q) (hg : Fits g v r) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hx : 2*x ≤ 1+z) (hv : Project y q x z V) (hu : Project v r x z Y)
    (h : clearsBox b g D W S Z = true) :
    val2 D*z ≤ scale y*V + scale v*Y + val2 Z*(1-z) + val2 W + val2 S*singlet x z +
      (price y (val b.a) - price y q + (price v (val g.a) - price v r))*z := by
  simp only [clearsBox, Bool.and_eq_true, decide_eq_true_eq, Nat.add_eq, Nat.mul_eq] at h
  obtain ⟨⟨⟨⟨⟨hl,hk⟩,hm⟩,ha⟩,hc⟩,hd⟩ := h
  obtain ⟨bl,bu,hb'⟩ := hb.project hl hz hz1 hx hv
  obtain ⟨gl,gu,hg'⟩ := hg.project hk hz hz1 hx hu
  have hh := scaled hm
  have h0 := scaled ha
  have h1 := scaled hc
  have h2 := scaled hd
  simp only [vadd, vdouble, vunit, show ∀ n m, val2 (n+m) = val2 n + val2 m from
    fun n m => by unfold val2; rw [Nat.cast_add,add_div]] at hh h0 h1 h2
  have htri := triangle_sum
    (b := b.bill q + g.bill r) (f := val3 b.cost + val3 g.cost)
    (r := val3 b.risk + val3 g.risk)
    (a := val3 b.pos + val3 g.pos - val3 b.neg - val3 g.neg)
    (j := b.projected y q + g.projected v r)
    (d := val2 D - (price y (val b.a) - price y q + (price v (val g.a) - price v r)))
    (w := val2 W) (s := val2 S) (h := val2 Z)
    hz hz1 hx (by linarith only [bl,gl,hh,hb.bonus_le,hg.bonus_le])
      (by linarith only [bu,gu,h0]) (by linarith only [h1,hb.capBonus_le,hg.capBonus_le])
      (by linarith only [bu,gu,h2,hb.price_mono,hg.price_mono])
  unfold ProjectRow at hb' hg'
  linarith only [htri,hb',hg']

end QuantumXY.Refined.Cert
end
end

section
-- QuantumXY.SmallRow
/-! A fixed bid when the second endpoint has a small row value.
Its charge is nonpositive even with totalized division at r = 0. -/
noncomputable section
namespace QuantumXY.Refined

lemma small_row_score {t q r y v : ℝ} (ht : 3/10 ≤ t) (ht1 : t ≤ 1) (hq : 4/10 ≤ q) (hr : 0 ≤ r)
    (hy : y ≤ 1) (hv : v ≤ 5/100) : 1/10 ≤ score t q r y v := by
  apply le_trans _ (bid_le 200 t q r y v)
  have hs : lossK 200 = 1/13 := by norm_num [lossK]
  have hb : boostK 200 = 5/13 := by norm_num [boostK]
  have hc : 63/100 ≤ Cert.curve t := by
    unfold Cert.curve
    linarith only [sq_nonneg t, sq_nonneg (t^2), sq_nonneg (t^3),
      sq_nonneg (t^4), sq_nonneg (t^5)]
  have hu : charge (1/13) y / q ≤ 17/100 := by
    apply (div_le_iff₀ (by linarith only [hq] : 0 < q)).mpr
    unfold charge unitCost α
    linarith only [hy, hq]
  have hw : charge (1/13) v / r ≤ 0 := by
    rw [div_eq_mul_inv]
    apply mul_nonpos_of_nonpos_of_nonneg _ (inv_nonneg.mpr hr)
    unfold charge unitCost α
    linarith only [hv]
  have he : 17/1000 ≤ charge (1/13) t := by
    unfold charge unitCost α
    linarith only [ht]
  rw [bid, hs, hb]
  linarith only [hu, hw, he, hc, sq_le_sq' (by linarith only [ht] : -1 ≤ t) ht1]

end QuantumXY.Refined
end
end

section
-- QuantumXY.LeafSound
/-! Soundness of a single leaf. Narrowing uses the order, triangle and
minor constraints. The last check either pays the whole price from the
matching budget or supplies a triplet witness at each endpoint. -/
namespace QuantumXY.Refined.Cert
noncomputable section

def Box.u (b : Box) := max b.ql b.rl

def Box.a (b : Box) := min b.qh
  (min (cap b.yl b.yh b.th) (limit (b.yh*b.vh) b.rl))

def Box.d (b : Box) := min b.rh
  (min b.a (min (cap b.vl b.vh b.th) (limit (b.yh*b.vh) b.u)))

/-- Enclose the price minus the vertex credit together at the two
positive-z corners. Remove the two unit offsets after adding the bounds. -/
def Box.owed (b : Box) :=
  (debtHi b.yl b.yh b.a + debtHi b.vl b.vh b.d - 2004000)*U

def Box.value (b : Box) (k : ℕ) :=
  if k = 511 ∧ 1300000 ≤ b.tl ∧ 400000 ≤ b.u ∧ b.vh ≤ 50000 then 100000
  else gain (ph b.tl b.th + bonus b.tl b.th k) b.tl b.u b.a b.yh b.rl b.d b.vh k

def Box.cut (b : Box) (k : ℕ) :=
  cutLo (tiltLo b.th b.yl b.vl b.u b.rl) (b.value k)

def Box.cash (b : Box) (k : ℕ) := U*ex b.tl b.th + b.cut k

def Box.due (b : Box) (k : ℕ) := b.owed - b.cut k

def Box.reserve (b : Box) :=
  (creditLo b.yl b.yh + creditLo b.vl b.vh)*U

def Box.first (b : Box) (code : ℕ) :=
  tile b.u b.a b.yl b.yh ((code >>> 12)%2097152) ((code >>> 54)%1048576)

def Box.second (b : Box) (code : ℕ) :=
  tile b.rl b.d b.vl b.vh ((code >>> 33)%2097152) ((code >>> 74)%1048576)

/-- Unfolding the scalar check gives the interval test used below, on arbitrary
boxes and codes. This is definitional equality, including the empty-box cases. -/
theorem leaf_eq (b : Box) (code : ℕ) : leaf b code =
  let k := if code % 8 = 0 then 0 else (code >>> 3) % 512
  decide (b.yh ≤ U) && decide (b.vh ≤ U) && decide (b.th ≤ 2*U) &&
  (decide (b.a < b.u) || decide (b.d < b.rl) || decide (b.yh*b.vh < b.u*b.rl) ||
    if code % 8 = 2 then
      clearsBox (b.first code) (b.second code) (b.due k) (b.cash k) (specLo (b.value k)) b.reserve
    else decide (b.due k ≤ b.cash k)) := by rfl

private lemma val_le_iff {a b : ℕ} : val a ≤ val b ↔ a ≤ b := by
  rw [val_eq, val_eq, div_le_div_iff_of_pos_right (by norm_num)]
  exact Nat.cast_le

private lemma val2_le_iff {a b : ℕ} : val2 a ≤ val2 b ↔ a ≤ b := by
  unfold val2
  rw [div_le_div_iff_of_pos_right (by norm_num)]
  exact Nat.cast_le

private lemma val2_mul (a b : ℕ) : val2 (a*b) = val a * val b := by
  rw [val2, Nat.cast_mul, val_eq, val_eq]
  ring

private lemma val2_nonneg (a : ℕ) : 0 ≤ val2 a := by
  unfold val2
  positivity

private lemma le_min_val {x : ℝ} {a b : ℕ} (ha : x ≤ val a) (hb : x ≤ val b) :
    x ≤ val (min a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact ha
  rw [min_eq_right h]; exact hb

private lemma limit_bound {x : ℝ} {a m : ℕ} (hx : x ≤ 1) (hm : x*val a ≤ val2 m) :
    x ≤ val (limit m a) := by
  unfold limit
  split
  · rwa [val_one]
  next h =>
    have ha := Nat.pos_of_ne_zero h
    have hu : m ≤ (1+m/a)*a := by
      rw [add_mul, one_mul, mul_comm (m/a) a]
      have := Nat.mod_lt m ha
      have := Nat.div_add_mod m a
      omega
    have hp : 0 < val a := by rw [val_eq]; positivity
    apply le_of_mul_le_mul_right _ hp
    rw [← val2_mul]
    exact hm.trans (val2_le_iff.mpr hu)

private lemma triangle {q y t : ℝ} {i : ℕ} (hq : 0 ≤ q) (hy : 0 ≤ y)
    (ht : 1+t ≤ val i) (h : 2*q*(1-y*t) ≤ 1-y^2 + 4/100000) :
    2*q*(1-y*(val i-1)) ≤ 1-y^2 + 4/100000 := by
  linarith only [h, mul_le_mul_of_nonneg_left ht (mul_nonneg hq hy)]

private lemma narrow {b : Box} {p : Point} (hp : Inside b p)
    (h₁ : p.q ≤ val (cap b.yl b.yh b.th)) (h₂ : p.r ≤ val (cap b.vl b.vh b.th)) :
    val b.u ≤ p.q ∧ p.q ≤ val b.a ∧ p.r ≤ val b.d ∧ b.u*b.rl ≤ b.yh*b.vh := by
  have hu : val b.u ≤ p.q := by
    unfold Box.u
    rcases le_total b.ql b.rl with h | h
    · rw [max_eq_right h]; exact hp.rl.trans p.order
    rw [max_eq_left h]; exact hp.ql
  have hm : p.q*p.r ≤ val2 (b.yh*b.vh) := by
    rw [val2_mul]
    exact p.minor.trans (mul_le_mul hp.yh hp.vh p.v0 (val_nonneg _))
  have hq : p.q ≤ 1 := by linarith only [p.side, p.y1]
  have ha : p.q ≤ val b.a :=
    le_min_val hp.qh (le_min_val h₁ (limit_bound hq
      ((mul_le_mul_of_nonneg_left hp.rl p.q0).trans hm)))
  have hr : p.r * val b.u ≤ val2 (b.yh*b.vh) := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hu p.r0).trans hm
  refine ⟨hu, ha, le_min_val hp.rh (le_min_val (p.order.trans ha)
    (le_min_val h₂ (limit_bound (p.order.trans hq) hr))), val2_le_iff.mp ?_⟩
  rw [val2_mul]
  exact (mul_le_mul hu hp.rl (val_nonneg _) p.q0).trans hm

private lemma owed_bound {b : Box} {p : Point} (hp : Inside b p)
    (hy : b.yh ≤ U) (hv : b.vh ≤ U) :
    price p.y (val b.a) + price p.v (val b.d) - 4*c0 - credit p.y - credit p.v ≤ val2 b.owed := by
  have hq := debt_bound hp.yl hp.yh hy (le_refl (val b.a))
  have hr := debt_bound hp.vl hp.vh hv (le_refl (val b.d))
  let m := debtHi b.yl b.yh b.a + debtHi b.vl b.vh b.d
  have h : m ≤ m - 2004000 + 2004000 := by omega
  have hh := val_mono h
  change _ ≤ val2 ((m - 2004000)*U)
  rw [val2_mul, val_one, mul_one]
  simp only [val_eq, Nat.cast_add, c0] at hh hq hr ⊢
  have hm : (m:ℝ) = (debtHi b.yl b.yh b.a : ℝ) + (debtHi b.vl b.vh b.d : ℝ) := by
    simp only [m, Nat.cast_add]
  push_cast at hh
  linarith only [hm, hh, hq, hr]

private lemma reserve_bound {b : Box} {p : Point}
    (hy : val (creditLo b.yl b.yh) ≤ credit p.y)
    (hv : val (creditLo b.vl b.vh) ≤ credit p.v) :
    val2 b.reserve ≤ credit p.y + credit p.v := by
  unfold Box.reserve
  rw [val2_mul, val_one, mul_one]
  simp only [val_eq, Nat.cast_add, add_div]
  exact add_le_add (by simpa only [val_eq] using hy) (by simpa only [val_eq] using hv)

private lemma bid_bound {b : Box} {p : Point} (k : ℕ) (hp : Inside b p)
    (hu : val b.u ≤ p.q) (ha : p.q ≤ val b.a) (hd : p.r ≤ val b.d)
    (hth : b.th ≤ 2*U) (hc : val (ph b.tl b.th) ≤ curve p.t) :
    val (b.value k) ≤ score p.t p.q p.r p.y p.v := by
  have ht1 : p.t ≤ 1 := by
    have h := hp.th.trans (val_mono hth)
    norm_num [val_eq,U] at h
    linarith only [h]
  unfold Box.value
  split
  · next h =>
      have hl := hp.tl
      have hv := hp.vh
      have ht := val_mono h.2.1
      have hq := val_mono h.2.2.1
      have hg := val_mono h.2.2.2
      norm_num [val_eq] at hl ht hq hg hu hv ⊢
      exact small_row_score (by linarith only [hl, ht]) ht1 (by linarith only [hu, hq])
        p.r0 p.y1 (by linarith only [hg, hv])
  · exact gain_le_score hp.tl hu ha hp.rl hd hp.yh hp.vh (bonus_bound k hp.tl hp.th hth hc)

/-- Every admissible point in an accepted box has a valid edge comparison.
The three early rejections of the domain are impossible for such a point. -/
theorem leaf_sound {b : Box} {code : ℕ} (h : leaf b code = true) : Valid b := by
  intro p hp
  let k := if code % 8 = 0 then 0 else (code >>> 3) % 512
  simp only [leaf_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hy, hv⟩, ht⟩, h⟩ := h
  obtain ⟨h₂, h₃, h₃', hzy, h₄⟩ := star_bounds hp.yl hp.yh hy ht p.q0 p.side
    (triangle p.q0 p.y0 hp.th p.tri)
  obtain ⟨h₆, h₇, h₇', hzv, h₈⟩ := star_bounds hp.vl hp.vh hv ht p.r0 p.side'
    (triangle p.r0 p.v0 hp.th p.tri')
  obtain ⟨hu, ha, hd, hm⟩ := narrow hp h₄ h₈
  rcases h with ((h|h)|h)|h
  · exact (not_lt_of_ge (val_le_iff.mp (hu.trans ha)) h).elim
  · exact (not_lt_of_ge (val_le_iff.mp (hp.rl.trans hd)) h).elim
  · exact (not_lt_of_ge hm h).elim
  have hq : p.q ≤ 1 := by linarith only [p.side, p.y1]
  have hD := owed_bound hp hy hv
  obtain ⟨hc, he⟩ := phase_bounds hp.tl hp.th ht
  intro a v ha1 hv1 ha0 hv0 x z V Y hz hz1 hx hV hY
  have hj : b.yl ≤ U := (val_le_iff.mp (hp.yl.trans hp.yh)).trans hy
  have hk : b.vl ≤ U := (val_le_iff.mp (hp.vl.trans hp.vh)).trans hv
  have htlt := tiltLo_le hp.th hp.yl hp.vl hu hp.rl ha0 hv0 ht hj hk ha1 hv1
  obtain ⟨hw, hs⟩ := pot_bounds he htlt (bid_bound k hp hu ha hd ht hc) hz
  change val2 (b.cash k) + val2 (b.cut k)*z ≤ _ at hw
  have hdue : val2 b.owed ≤ val2 (b.due k) + val2 (b.cut k) := by
    have hh : b.owed ≤ b.due k + b.cut k := by unfold Box.due; omega
    simpa only [val2, Nat.cast_add, add_div] using val2_le_iff.mpr hh
  have hcut := mul_le_mul_of_nonneg_right hdue hz
  have hZ := reserve_bound (p := p) (b := b) hzy hzv
  have hD' := mul_le_mul_of_nonneg_right hD hz
  have hr := mul_le_mul_of_nonneg_right hZ (sub_nonneg.mpr hz1)
  have hs' := mul_le_mul_of_nonneg_right hs (singlet_bounds hx).1
  split at h
  · have hF : Fits (b.first code) p.y p.q := ⟨hu, ha, h₂, h₃, h₃', hq, p.y0⟩
    have hG : Fits (b.second code) p.v p.r :=
      ⟨hp.rl, hd, h₆, h₇, h₇', p.order.trans hq, p.v0⟩
    have hm := triplet_sound (D := b.due k) (W := b.cash k) (S := specLo (b.value k))
      hF hG hz hz1 hx hV hY h
    change val2 (b.due k)*z ≤ _ + (price p.y (val b.a) - price p.y p.q +
      (price p.v (val b.d) - price p.v p.r))*z at hm
    linarith only [hm,hD',hr,hs',hw,hcut]
  · have hh : b.due k ≤ b.cash k := of_decide_eq_true h
    have hV0 : 0 ≤ V := by simpa using hV 0 0 le_rfl zero_lt_one
    have hY0 : 0 ≤ Y := by simpa using hY 0 0 le_rfl zero_lt_one
    have hsz := mul_nonneg (val2_nonneg (specLo (b.value k))) (singlet_bounds hx).1
    have mono {y q r : ℝ} (hy : 0 ≤ y) (h : q ≤ r) : price y q*z ≤ price y r*z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by unfold L; positivity)) hz
    linarith only [hD', mono p.y0 ha, mono p.v0 hd, hcut, mul_le_of_le_one_right (val2_nonneg (b.due k)) hz1,
      val2_le_iff.mpr hh, hw, hr, hs', hsz, mul_nonneg (scale_pos p.y0).le hV0,
      mul_nonneg (scale_pos p.v0).le hY0, mul_nonneg (val2_nonneg b.reserve) (sub_nonneg.mpr hz1)]

end
end QuantumXY.Refined.Cert
end

section
-- QuantumXY.TreeSound
/-! Every binary cut covers its entire parent, including the boundary.
This applies both to encoded subtrees and to the outer assembly. -/
namespace QuantumXY.Refined.Cert

private theorem join_valid {b : Box} (i k : ℕ) (hl : Valid (leftBox b i k))
    (hr : Valid (rightBox b i k)) : Valid b := by
  intro p h
  unfold leftBox at hl
  unfold rightBox at hr
  by_cases h0 : i = 3
  · rw [if_pos h0] at hl hr
    rcases le_total (1+p.t) (val k) with hh | hh
    · exact hl p ⟨h.tl,hh,h.yl,h.yh,h.vl,h.vh,h.ql,h.qh,h.rl,h.rh⟩
    · exact hr p ⟨hh,h.th,h.yl,h.yh,h.vl,h.vh,h.ql,h.qh,h.rl,h.rh⟩
  rw [if_neg h0] at hl hr
  by_cases h1 : i = 4
  · rw [if_pos h1] at hl hr
    rcases le_total p.y (val k) with hh | hh
    · exact hl p ⟨h.tl,h.th,h.yl,hh,h.vl,h.vh,h.ql,h.qh,h.rl,h.rh⟩
    · exact hr p ⟨h.tl,h.th,hh,h.yh,h.vl,h.vh,h.ql,h.qh,h.rl,h.rh⟩
  rw [if_neg h1] at hl hr
  by_cases h2 : i = 5
  · rw [if_pos h2] at hl hr
    rcases le_total p.v (val k) with hh | hh
    · exact hl p ⟨h.tl,h.th,h.yl,h.yh,h.vl,hh,h.ql,h.qh,h.rl,h.rh⟩
    · exact hr p ⟨h.tl,h.th,h.yl,h.yh,hh,h.vh,h.ql,h.qh,h.rl,h.rh⟩
  rw [if_neg h2] at hl hr
  by_cases h3 : i = 6
  · rw [if_pos h3] at hl hr
    rcases le_total p.q (val k) with hh | hh
    · exact hl p ⟨h.tl,h.th,h.yl,h.yh,h.vl,h.vh,h.ql,hh,h.rl,h.rh⟩
    · exact hr p ⟨h.tl,h.th,h.yl,h.yh,h.vl,h.vh,hh,h.qh,h.rl,h.rh⟩
  rw [if_neg h3] at hl hr
  rcases le_total p.r (val k) with hh | hh
  · exact hl p ⟨h.tl,h.th,h.yl,h.yh,h.vl,h.vh,h.ql,h.qh,h.rl,hh⟩
  · exact hr p ⟨h.tl,h.th,h.yl,h.yh,h.vl,h.vh,h.ql,h.qh,hh,h.rh⟩

private theorem check_valid (single : ∀ {b code}, leaf b code = true → Valid b)
    {n : ℕ} {b : Box} {w : ℕ} (h : check n b w = true) : Valid b := by
  induction n generalizing b w with
  | zero => simp [check] at h
  | succ n ih =>
    rw [check] at h
    split at h
    · exact single h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    exact join_valid (w % 8) ((w >>> 3) % 2097152) (ih hl) (ih hr)

theorem Cover.valid (single : ∀ {b code}, leaf b code = true → Valid b)
    {b : Box} (h : Cover b) : Valid b := by
  induction h with
  | verified n w h => exact check_valid single h
  | join i k _ _ hl hr => exact join_valid i k hl hr

theorem ordered (h : Valid root) {t y v q r : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (ho : r ≤ q) (hm : q*r ≤ y*v)
    (hb : 2*q ≤ 1+y) (hb' : 2*r ≤ 1+v)
    (hc : 2*q*(1-y*t) ≤ 1-y^2 + 4/100000)
    (hc' : 2*r*(1-v*t) ≤ 1-v^2 + 4/100000) : Clears t y v q r := by
  apply h ⟨t,y,v,q,r,hy,hy',hv,hv',hq,hr,ho,hm,hb,hb',hc,hc'⟩
  constructor <;> norm_num [val_eq,root,U] <;> linarith

end QuantumXY.Refined.Cert
end

section
-- QuantumXY.Uniform
namespace QuantumXY.Refined

/-- The triplet witnesses exist throughout the real domain, in either orientation. -/
theorem uniform : Uniform := by
  have h : Cert.Valid Cert.root := Cert.Cover.valid Cert.leaf_sound Cert.full_cover
  intro t y v q r ht ht' hy hy' hv hv' hq hr hm hb hb' hc hc'
  rcases le_total r q with hq' | hr'
  · exact Cert.ordered h ht ht' hy hy' hv hv' hq hr hq' hm hb hb' hc hc'
  · apply Clears.symm
    exact Cert.ordered h ht ht' hv hv' hy hy' hr hq hr'
      (by rwa [mul_comm r q, mul_comm v y]) hb' hb hc' hc

end QuantumXY.Refined

namespace QuantumXY.Refined.Cert

/-- A point test for the triplet payment, with the triangle parameters of the paper. -/
theorem worked_leaf :
    let b : Box := ⟨1500000,1500000,500000,500000,500000,500000,500000,500000,500000,500000⟩
    let code := 2+8*269+350000*2^54+350000*2^74
    b.value 269 = 270409 ∧ b.owed = 997972000000 ∧ b.cut 269 = 152231036976 ∧
    b.cash 269 = 165402036976 ∧ b.reserve = 184696000000 ∧
    specLo (b.value 269) = 713761995264 ∧ leaf b code = true := by
  decide +kernel

end QuantumXY.Refined.Cert
end

section
-- QuantumXY.Partition
/-! Block products expressed in the computational basis. Unpaired sites
are exactly the complement of the union of the disjoint two-site blocks. -/
noncomputable section
namespace QuantumXY.Qubit
open Refined
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma mem_singles {i : V} {E : Finset (V × V)} :
    i ∈ singles E ↔ ∀ e ∈ E, ¬hit i e := by
  classical
  rw [singles,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨Finset.mem_univ _,h⟩⟩

lemma singles_insert (e : V × V) (E : Finset (V × V)) :
    singles (insert e E) = ((singles E).erase e.1).erase e.2 := by
  ext i
  rw [mem_singles,Finset.forall_mem_insert,Finset.mem_erase,Finset.mem_erase,mem_singles]
  unfold hit
  exact ⟨fun h => ⟨fun hx => h.1 (Or.inr hx.symm),fun hx => h.1 (Or.inl hx.symm),h.2⟩,
    fun h => ⟨fun hx => hx.elim (fun h₁ => h.2.1 h₁.symm) (fun h₂ => h.1 h₂.symm),h.2.2⟩⟩

lemma split_prod (f : V → ℂ) {E : Finset (V × V)} (he : Separated E) :
    (∏ i, f i) = (∏ i ∈ singles E, f i) * ∏ e ∈ E, f e.1 * f e.2 := by
  induction E using Finset.induction_on with
  | empty => simp [singles]
  | @insert e E h ih =>
    have hn := he.1 e (Finset.mem_insert_self _ _)
    have hd (a) (ha : a ∈ E) : ¬touch e a := fun hh =>
      h ((he.2 e (Finset.mem_insert_self _ _) a (Finset.mem_insert_of_mem ha) hh).symm ▸ ha)
    have hx : e.1 ∈ singles E := mem_singles.mpr fun a ha hh =>
      hd a ha (hh.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inl h))))
    have hy : e.2 ∈ (singles E).erase e.1 := Finset.mem_erase.mpr ⟨hn.symm,
      mem_singles.mpr fun a ha hh => hd a ha
        (hh.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h))))⟩
    have he' : Separated E := ⟨fun a ha => he.1 a (Finset.mem_insert_of_mem ha),
      fun a ha b hb => he.2 a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)⟩
    rw [ih he',← Finset.prod_erase_mul _ f hx,← Finset.prod_erase_mul _ f hy,
      singles_insert,Finset.prod_insert h]
    ring

variable {G : Graph V}

omit [DecidableEq V] in
lemma sep (m : Matching G) (loopless : ∀ i, G.q i i = 0) : Separated m.edges := by
  refine ⟨?_,m.disjoint⟩
  rintro ⟨i,j⟩ h (rfl : i = j)
  have he := m.pos (i,i) h
  simp [weight,loopless] at he

end QuantumXY.Qubit
end
end

section
-- QuantumXY.TensorBlocks
/-! Local unit vectors and exact factorization of the full amplitude. -/
noncomputable section
namespace QuantumXY.Qubit
variable {V : Type*}

def localOne (z : V → ℂ) (i : V) (b : Bool) : ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ * (if b then z i else 1)

def localTwo (s : Shape V) (z : V → ℂ) (e : V × V) (b c : Bool) : ℂ :=
  ((if b = c then s.low e else s.high e : ℝ) : ℂ) *
    (localOne z e.1 b * localOne z e.2 c)

lemma local_one_sq {z : V → ℂ} (hz : ∀ i, ‖z i‖ = 1) (i : V) (b : Bool) :
    ‖localOne z i b‖^2 = (2:ℝ)⁻¹ := by
  have he : ‖if b then z i else 1‖ = 1 := by split <;> simp [hz]
  rw [localOne,norm_mul,he,mul_one,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma local_two_sq (s : Shape V) {z : V → ℂ} (hz : ∀ i, ‖z i‖ = 1)
    (e : V × V) (b c : Bool) :
    ‖localTwo s z e b c‖^2 = (if b = c then s.low e else s.high e)^2 / 4 := by
  rw [localTwo,norm_mul,norm_mul,mul_pow,mul_pow,local_one_sq hz,local_one_sq hz,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

variable [Fintype V] [DecidableEq V] {G : Graph V}

lemma local_prod (z : V → ℂ) (x : V → Bool) :
    (∏ i, localOne z i (x i)) =
      ((Real.sqrt (Fintype.card (V → Bool) : ℝ) : ℂ))⁻¹ * azimuth z x := by
  have he : Real.sqrt (Fintype.card (V → Bool) : ℝ) = Real.sqrt 2 ^ Fintype.card V := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
      ← pow_mul,mul_comm (Fintype.card V),pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp only [localOne,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    inv_pow,he,Complex.ofReal_pow,azimuth]

theorem Shape.blocks (s : Shape V) (m : Matching G) (loopless : ∀ i, G.q i i = 0)
    {z : V → ℂ} (hz : ∀ i, ‖z i‖ = 1) : BlockProduct (s.state m z) := by
  refine ⟨m.edges,localOne z,localTwo s z,sep m loopless,?_,?_,?_⟩
  · intro i _
    rw [local_one_sq hz,local_one_sq hz]
    norm_num
  · intro e _
    simp only [local_two_sq s hz]
    norm_num
    linarith only [s.unit e]
  intro x
  have hp := split_prod (fun i => localOne z i (x i)) (sep m loopless)
  rw [local_prod] at hp
  change (Real.sqrt (Fintype.card (V → Bool) : ℝ))⁻¹ • (s.amp m.edges x • azimuth z x) = _
  rw [Complex.real_smul,Complex.real_smul,Complex.ofReal_inv,
    mul_left_comm, hp, Shape.amp, Complex.ofReal_prod]
  simp only [localTwo,Shape.fac,Finset.prod_mul_distrib]
  ring

theorem zero_blocks :
    BlockProduct (EuclideanSpace.single (fun _ : V => false) (1 : ℂ)) := by
  refine ⟨∅,fun _ b => if b then 0 else 1,fun _ _ _ => 0,by simp [Separated],
    fun _ _ => by norm_num,by simp,?_⟩
  intro x
  by_cases he : x = fun _ => false
  · subst x
    simp [EuclideanSpace.single]
  have hx : ∃ i, x i ≠ false := by simpa [funext_iff] using he
  obtain ⟨i,hi⟩ := hx
  have h : x i = true := by simpa using hi
  rw [EuclideanSpace.single,PiLp.single_apply,if_neg he]
  rw [show singles (∅ : Finset (V × V)) = Finset.univ by simp [singles],Finset.prod_empty,mul_one]
  exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])).symm

end QuantumXY.Qubit
end
end

section
-- QuantumXY.Chord
/-! A rational unit vector from a near-unit row. Reflect the opposite
coordinate pole about the orthogonal complement of the chord. The pole
is chosen from the sign of the approximate row itself. -/
noncomputable section
namespace QuantumXY.Chord
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def restore (b y : H) := (2 * inner ℝ (y+b) b / ‖y+b‖^2) • (y+b) - b

lemma length {b y : H} (hb : ‖b‖ = 1) (hs : 0 ≤ inner ℝ y b) : 1 ≤ ‖y+b‖ := by
  have he := norm_add_sq_real y b
  rw [hb] at he
  nlinarith [norm_nonneg (y+b),sq_nonneg ‖y‖]

theorem unit {b y : H} (hb : ‖b‖ = 1) (hs : 0 ≤ inner ℝ y b) :
    ‖restore b y‖ = 1 := by
  have hn : 0 < ‖y+b‖ := by linarith [length hb hs]
  have he : ‖restore b y‖ ^ 2 = 1 := by
    unfold restore
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_left,hb]
    field_simp
    ring
  nlinarith [norm_nonneg (restore b y)]

theorem repair {b y : H} (hb : ‖b‖ = 1) (hs : 0 ≤ inner ℝ y b) :
    ‖restore b y - y‖ ≤ |1-‖y‖^2| := by
  have hn := length hb hs
  have hp : 0 < ‖y+b‖ := by linarith
  have he : restore b y - y = ((1-‖y‖^2)/‖y+b‖^2) • (y+b) := by
    have hh : 2 * inner ℝ (y+b) b / ‖y+b‖^2 = (1-‖y‖^2)/‖y+b‖^2 + 1 := by
      field_simp
      rw [inner_add_left,real_inner_self_eq_norm_sq,norm_add_sq_real,hb]
      ring
    rw [restore,hh,add_smul,one_smul]
    abel
  rw [he,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hp _)]
  field_simp
  nlinarith [abs_nonneg (1-‖y‖^2)]

theorem stable {b y x : H} (hb : ‖b‖ = 1) (hs : 0 ≤ inner ℝ y b) (hx : ‖x‖ = 1)
    {δ : ℝ} (hd : ‖y-x‖ ≤ δ) (hu : δ ≤ 1) : ‖restore b y - x‖ ≤ 4*δ := by
  have hl := (abs_norm_sub_norm_le y x).trans hd
  rw [hx] at hl
  have he : |1-‖y‖^2| ≤ 3*δ := by
    rw [show 1-‖y‖^2 = -(‖y‖-1)*(‖y‖+1) by ring,abs_mul,abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ ‖y‖+1),mul_comm 3]
    exact mul_le_mul hl (by linarith [(abs_le.mp hl).2]) (by positivity) (by linarith [norm_nonneg (y-x)])
  exact (norm_sub_le_norm_sub_add_norm_sub _ y _).trans
    ((add_le_add ((repair hb hs).trans he) hd).trans (by linarith))

end QuantumXY.Chord
end
end

section
-- QuantumXY.RationalRows
/-! Rounding a near-optimal SDP factor to rational unit rows without
using arbitrary real comparisons on the resulting matching weights. -/

namespace QuantumXY.Chord
variable {V : Type*} [Fintype V] [DecidableEq V]

def scale (V : Type*) [Fintype V] : ℕ := 10^25 * (Fintype.card V+1)

def row (m : V → ℤ) (j : V) : ℚ := m j / (scale V : ℚ)
def pole (i : V) (m : V → ℤ) (j : V) : ℚ :=
  if j = i then if 0 ≤ row m i then 1 else -1 else 0

/-- Only rational operations on the integer input and a single sign test. -/
def decode (i : V) (m : V → ℤ) (j : V) : ℚ :=
  let d := fun k => row m k + pole i m k
  (2 * (∑ k, d k * pole i m k) / (∑ k, d k * d k)) * d j - pole i m j

noncomputable section

def realRow (q : V → ℚ) : EuclideanSpace ℝ V := WithLp.toLp 2 fun j => (q j : ℝ)

omit [Fintype V] [DecidableEq V] in
lemma realRow_apply (q : V → ℚ) (j : V) : realRow q j = (q j : ℝ) := rfl

theorem decode_eq (i : V) (m : V → ℤ) :
    realRow (decode i m) = restore (realRow (pole i m)) (realRow (row m)) := by
  ext j
  unfold restore
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.sub_apply,PiLp.smul_apply,PiLp.inner_apply,Real.inner_apply,
    PiLp.add_apply,realRow_apply,smul_eq_mul,decode]
  push_cast
  rfl

lemma pole_ok (i : V) (m : V → ℤ) :
    ‖realRow (pole i m)‖ = 1 ∧ 0 ≤ inner ℝ (realRow (row m)) (realRow (pole i m)) := by
  let s : ℝ := if 0 ≤ row m i then 1 else -1
  have he : realRow (pole i m) = EuclideanSpace.single i s := by
    ext j
    by_cases hj : j = i <;> by_cases hi : 0 ≤ row m i <;>
      simp [realRow_apply,pole,EuclideanSpace.single,s,hj,hi]
  rw [he,EuclideanSpace.inner_single_right,realRow_apply]
  constructor
  · rw [EuclideanSpace.single,PiLp.norm_single]
    unfold s
    split <;> norm_num
  simp only [starRingEnd_apply,star_trivial]
  unfold s
  split
  next h => rw [one_mul]; exact_mod_cast h
  next h => rw [neg_one_mul,neg_nonneg]; exact_mod_cast (le_of_not_ge h)

theorem decode_unit (i : V) (m : V → ℤ) : ‖realRow (decode i m)‖ = 1 := by
  rw [decode_eq]
  exact unit (pole_ok i m).1 (pole_ok i m).2

omit [DecidableEq V] in
lemma error (z : EuclideanSpace ℝ V) (h : ∀ j, |z j| ≤ 1 / (scale V : ℝ)) :
    ‖z‖ ≤ 1/10^25 := by
  have he : ‖z‖^2 = ∑ j, |z j|^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply,Real.inner_apply,sq_abs,← sq]
  have hl : ∑ j, |z j| ≤ 1/(10:ℝ)^25 := by
    refine (Finset.sum_le_sum (fun j _ => h j)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,scale]
    push_cast
    field_simp
    linarith
  have hh : ‖z‖^2 ≤ (∑ j, |z j|)^2 := by
    rw [he]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  nlinarith [show 0 ≤ ∑ j, |z j| by positivity]

end
end QuantumXY.Chord
end

section
-- QuantumXY.RationalPrimal
noncomputable section
namespace QuantumXY.Chord
variable {V : Type*} [Fintype V] [DecidableEq V]

def rows (m : V → V → ℤ) (i : V) := realRow (decode i (m i))

def Near (x : V → EuclideanSpace ℝ V) (m : V → V → ℤ) :=
  ∀ i j, |(row (m i) j : ℝ) - x i j| ≤ 1 / (scale V : ℝ)

def Small (m : V → V → ℤ) := ∀ i j, |m i j| ≤ (scale V : ℤ)

omit [DecidableEq V] in
lemma near_exists {x : V → EuclideanSpace ℝ V} (hx : ∀ i, ‖x i‖ = 1) :
    ∃ m, Small m ∧ Near x m := by
  let m := fun i j => ⌊x i j * scale V⌋
  have hp : (0:ℝ) < scale V := by unfold scale; positivity
  refine ⟨m,fun i j => ?_,fun i j => ?_⟩
  · have hb := (PiLp.norm_apply_le (x i) j).trans_eq (hx i)
    rw [Real.norm_eq_abs,abs_le] at hb
    have hl := mul_le_mul_of_nonneg_right hb.1 hp.le
    have hu := mul_le_mul_of_nonneg_right hb.2 hp.le
    rw [abs_le]
    constructor
    · apply Int.le_floor.mpr
      push_cast
      linarith
    have h : (m i j : ℝ) ≤ scale V := (Int.floor_le _).trans (by linarith)
    exact_mod_cast h
  · unfold row
    push_cast
    rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_div_iff_of_pos_right hp,abs_le]
    unfold m
    constructor <;> linarith only [Int.floor_le (x i j * scale V),Int.lt_floor_add_one (x i j * scale V)]

def nearest (t : V → V → ℚ) (i j : V) := ⌊t i j * (scale V:ℚ) + 1/2⌋

omit [DecidableEq V] in
theorem near_of_estimate {x : V → EuclideanSpace ℝ V} (t : V → V → ℚ)
    (ht : ∀ i j, |(t i j:ℝ) - x i j| ≤ 1 / (2 * scale V : ℝ)) :
    Near x (nearest t) := by
  intro i j
  have hp : (0:ℝ) < scale V := by unfold scale; positivity
  have hh := ht i j
  rw [le_div_iff₀ (by positivity),← abs_of_pos (show (0:ℝ) < 2*scale V by positivity),
    ← abs_mul,abs_le] at hh
  have hl : (nearest t i j : ℝ) ≤ (t i j:ℝ)*scale V + 1/2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr (Int.floor_le (t i j * (scale V:ℚ) + 1/2))
    push_cast at h
    exact h
  have hu : (t i j:ℝ)*scale V + 1/2 < (nearest t i j:ℝ) + 1 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr (Int.lt_floor_add_one (t i j * (scale V:ℚ) + 1/2))
    push_cast at h
    exact h
  unfold row
  push_cast
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_div_iff_of_pos_right hp,abs_le]
  constructor <;> linarith only [hh.1,hh.2,hl,hu]

theorem primal (G : Graph V) {x : V → EuclideanSpace ℝ V} {m : V → V → ℤ}
    (hx : G.Primal x (1/10^23)) (hm : Near x m) :
    G.Primal (rows m) (1/10^22) := by
  have hu (i : V) : ‖rows m i‖ = 1 := decode_unit i (m i)
  have he (i : V) : ‖rows m i - x i‖ ≤ 4*(1/10^25) := by
    unfold rows
    rw [decode_eq]
    exact stable (pole_ok i _).1 (pole_ok i _).2 (hx.1 i)
      (error _ (hm i)) (by norm_num)
  have hb : G.arc (corr x) - G.arc (corr (rows m)) ≤ 8/10^25 := by
    rw [← Graph.arc_sub,← G.arc_const (8/10^25)]
    apply G.arc_mono
    intro i j
    have hl := abs_real_inner_le_norm (rows m i - x i) (x j)
    have hr := abs_real_inner_le_norm (rows m i) (rows m j - x j)
    rw [inner_sub_left,hx.1,mul_one] at hl
    rw [inner_sub_right,hu,one_mul] at hr
    unfold corr
    linarith only [(abs_le.mp hl).2,(abs_le.mp hr).2,he i,he j]
  exact ⟨hu,fun u h => by linarith only [hb,hx.2 u h]⟩

theorem finite_primal (G : Graph V) :
    ∃ m : V → V → ℤ, Small m ∧ G.Primal (rows m) (1/10^22) := by
  obtain ⟨x,hx⟩ := G.exists_primal (by norm_num : (0:ℝ) ≤ 1/10^23)
  obtain ⟨m,hs,hm⟩ := near_exists hx.1
  exact ⟨m,hs,primal G hx hm⟩

end QuantumXY.Chord
end
end

section
-- QuantumXY.MixtureCoin
/-! A fixed number of additional fair bits decides between the two states. -/
noncomputable section
namespace QuantumXY.Dyadic
open MeasureTheory

def initial {k l : ℕ} (h : l ≤ 2^k) : Finset (Word k) := Finset.univ.map (Fin.castLEEmb h)

lemma initial_mem {k l : ℕ} (h : l ≤ 2^k) (w : Word k) : w ∈ initial h ↔ w.val < l := by
  constructor
  · intro hm
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hm
    exact i.isLt
  intro hl
  exact Finset.mem_map.mpr ⟨⟨w.val,hl⟩,Finset.mem_univ _,rfl⟩

lemma mix {k l : ℕ} (h : l ≤ 2^k) (A B : ℝ) :
    (∫ w, if w.val < l then A else B ∂fair k) =
      (1-(l:ℝ)/2^k)*B + ((l:ℝ)/2^k)*A := by
  let s : Set (Word k) := ↑(initial h)
  have he : (fun w : Word k => if w.val < l then A else B) =
      fun w => B + s.indicator (fun _ => A-B) w := by
    funext w
    simp only [s,Set.indicator,Finset.mem_coe,initial_mem]
    split <;> ring
  rw [he,integral_add (integrable_const B) Integrable.of_finite,
    integral_indicator_const _ (Set.to_countable s).measurableSet,
    integral_const,probReal_univ,one_smul,smul_eq_mul]
  unfold s
  rw [fair_mass,initial,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  ring

def prob : ℝ := 603980 / 2^24

theorem mix24 (A B : ℝ) :
    (∫ w, if w.val < 603980 then A else B ∂fair 24) = (1-prob)*B + prob*A :=
  mix (by norm_num : 603980 ≤ 2^24) A B

end QuantumXY.Dyadic
end
end

section
-- QuantumXY.Weights
/-! Raw undirected edge weights may have isolated sites. Add a small
positive weight to every off-diagonal entry before normalizing. The
fixed slack in the rounded comparison covers the cost of this perturbation. -/
noncomputable section
namespace QuantumXY

namespace Weights
variable {V : Type*} [Fintype V] (W : Weights V)

/-- The oriented sum counts each undirected edge twice. -/
def total := ∑ e : V × V, W.w e.1 e.2

lemma total_nonneg : 0 ≤ W.total := Finset.sum_nonneg fun _ _ => W.nonneg _ _

lemma zero_weights (h : W.total = 0) (i j : V) : W.w i j = 0 := by
  have he : W.w i j ≤ W.total := Finset.single_le_sum
    (f := fun e : V × V => W.w e.1 e.2) (fun _ _ => W.nonneg _ _) (Finset.mem_univ (i,j))
  exact le_antisymm (he.trans_eq h) (W.nonneg _ _)

def degree (i : V) := ∑ j, W.w i j

theorem normalize (h : 0 < W.total) (hd : ∀ i, 0 < W.degree i) :
    ∃ G : Graph V, (∀ i, 0 < G.μ i) ∧ (∀ i, G.q i i = 0) ∧
      ∀ e : V × V, W.total * Refined.weight G e = W.w e.1 e.2 := by
  have hh (i j : V) : W.degree i / W.total * (W.w i j / W.degree i) =
      W.w i j / W.total := by
    have := hd i
    field_simp
  let G : Graph V := {
    μ := fun i => W.degree i / W.total
    q := fun i j => W.w i j / W.degree i
    μ0 := fun i => (div_pos (hd i) h).le
    q0 := fun i j => div_nonneg (W.nonneg i j) (hd i).le
    total := by
      rw [← Finset.sum_div,show ∑ i, W.degree i = W.total by
        simp only [degree,total,Fintype.sum_prod_type],
        div_self h.ne']
    row := fun i => by rw [← Finset.sum_div]; exact div_self (hd i).ne'
    balance := fun i j => by rw [hh,hh,W.symm i j] }
  refine ⟨G,fun i => div_pos (hd i) h,fun i => by simp [G,W.diag],?_⟩
  rintro ⟨i,j⟩
  change W.total * (W.degree i / W.total * (W.w i j / W.degree i)) = W.w i j
  rw [hh,mul_div_cancel₀ _ h.ne']

def epsilon :=
  W.total / ((Fintype.card (V × V) : ℝ)+1) / 10^8

variable [DecidableEq V]

def extra (i j : V) := if i = j then 0 else W.epsilon

lemma extra_nonneg (i j : V) : 0 ≤ W.extra i j := by
  have := W.total_nonneg
  unfold extra epsilon
  split <;> positivity

def padded : Weights V where
  w i j := W.w i j + W.extra i j
  nonneg i j := add_nonneg (W.nonneg i j) (W.extra_nonneg i j)
  symm i j := by rw [W.symm i j]; simp only [extra,eq_comm (a := i)]
  diag i := by simp [W.diag,extra]

lemma total_le : W.total ≤ W.padded.total :=
  Finset.sum_le_sum fun _ _ => le_add_of_nonneg_right (W.extra_nonneg _ _)

lemma budget : (∑ e : V × V, W.extra e.1 e.2) ≤ W.total / 10^8 := by
  have hn := W.total_nonneg
  have he : 0 ≤ W.epsilon := by unfold epsilon; positivity
  calc
    _ ≤ ∑ _e : V × V, W.epsilon := Finset.sum_le_sum fun e _ => by
      unfold extra
      split
      · exact he
      exact le_rfl
    _ = (Fintype.card (V × V) : ℝ)*W.epsilon := by simp
    _ ≤ ((Fintype.card (V × V) : ℝ)+1)*W.epsilon :=
      mul_le_mul_of_nonneg_right (by linarith) he
    _ = _ := by unfold epsilon; field_simp

lemma padded_positive (h : 0 < W.total) (i : V) : 0 < W.padded.degree i := by
  have hx : ∃ j, i ≠ j := by
    by_contra! hh
    have hz : W.total = 0 := Finset.sum_eq_zero fun e _ => by
      rw [← hh e.1,← hh e.2,W.diag]
    exact h.ne' hz
  obtain ⟨j,hj⟩ := hx
  have hp : 0 < W.extra i j := by rw [extra,if_neg hj]; unfold epsilon; positivity
  exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos (W.nonneg i j) hp)
    (Finset.single_le_sum (f := W.padded.w i) (fun _ _ => W.padded.nonneg _ _)
      (Finset.mem_univ j))

theorem prepare (h : 0 < W.total) :
    ∃ G : Graph V, (∀ i, 0 < G.μ i) ∧ (∀ i, G.q i i = 0) ∧
      ∀ e : V × V, W.padded.total * Refined.weight G e = W.padded.w e.1 e.2 :=
  W.padded.normalize (lt_of_lt_of_le h W.total_le) (W.padded_positive h)

end Weights
end QuantumXY
end
end

section
-- QuantumXY.EnhancedBlocksSum
/-! Sums over the Boolean cube factor into sums over singleton and pair blocks.
The block entries can be arbitrary complex numbers, including zero. -/
noncomputable section
namespace QuantumXY.Qubit
open Refined
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma bit_average (i : V) (F : (V → Bool) → ℂ) (g : Bool → ℂ)
    (hi : ∀ x, F (toggle i x) = F x) :
    (∑ x, F x * g (x i)) = (∑ x, F x) * ((g false + g true) / 2) := by
  let T (x : V → Bool) := F x * g (x i)
  have he := Equiv.sum_comp (Function.Involutive.toPerm (toggle i) (twice i)) T
  change (∑ x, T (toggle i x)) = ∑ x, T x at he
  have hb (x : V → Bool) : T x + T (toggle i x) = F x * (g false + g true) := by
    unfold T
    rw [hi, show toggle i x i = !(x i) by simp [toggle]]
    cases x i <;> simp [mul_add,add_comm]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => hb x)
  rw [Finset.sum_add_distrib,he,← Finset.sum_mul] at h
  change (∑ x, T x) = _
  rw [← mul_div_assoc, eq_div_iff (by norm_num : (2 : ℂ) ≠ 0), mul_two]
  exact h

private lemma pair_average (i j : V) (hij : i ≠ j)
    (F : (V → Bool) → ℂ) (g : Bool → Bool → ℂ)
    (hi : ∀ x, F (toggle i x) = F x) (hj : ∀ x, F (toggle j x) = F x) :
    (∑ x, F x * g (x i) (x j)) =
      (∑ x, F x) * ((g false false + g false true + g true false + g true true) / 4) := by
  let T (x : V → Bool) := F x * g (x i) (x j)
  have he := Equiv.sum_comp (Function.Involutive.toPerm (toggle i) (twice i)) T
  change (∑ x, T (toggle i x)) = ∑ x, T x at he
  let h (b : Bool) := g false b + g true b
  have hb (x : V → Bool) : T x + T (toggle i x) = F x * h (x j) := by
    unfold T h
    rw [hi, show toggle i x i = !(x i) by simp [toggle],
      show toggle i x j = x j by simp [toggle,hij.symm]]
    cases x i <;> simp [mul_add,add_comm]
  have ha := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => hb x)
  rw [Finset.sum_add_distrib,he,bit_average j F h hj] at ha
  change (∑ x, T x) = _
  unfold h at ha
  linear_combination ha / 2

private lemma single_sum (S : Finset V) (g : V → Bool → ℂ) :
    (∑ x : V → Bool, ∏ i ∈ S, g i (x i)) =
      (Fintype.card (V → Bool) : ℂ) * ∏ i ∈ S, (g i false + g i true) / 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hn ih =>
    let F (x : V → Bool) := ∏ k ∈ S, g k (x k)
    have hi (x : V → Bool) : F (toggle i x) = F x := by
      exact Finset.prod_congr rfl fun k hk => by
        simp [toggle, show k ≠ i by rintro rfl; exact hn hk]
    simp only [Finset.prod_insert hn]
    rw [show (∑ x : V → Bool, g i (x i) * ∏ k ∈ S, g k (x k)) =
        ∑ x, F x * g i (x i) from Finset.sum_congr rfl (fun _ _ => mul_comm _ _),
      bit_average i F (g i) hi]
    unfold F
    rw [ih]
    ring

private lemma block_average (E : Finset (V × V)) (S : Finset V)
    (he : Separated E) (hs : S ⊆ singles E)
    (g : V → Bool → ℂ) (h : V × V → Bool → Bool → ℂ) :
    (∑ x : V → Bool, (∏ i ∈ S, g i (x i)) * ∏ e ∈ E, h e (x e.1) (x e.2)) =
      (Fintype.card (V → Bool) : ℂ) * (∏ i ∈ S, (g i false + g i true) / 2) *
        ∏ e ∈ E, (h e false false + h e false true + h e true false + h e true true) / 4 := by
  induction E using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,mul_one,single_sum]
  | @insert e E hn ih =>
    have hm := Finset.mem_insert_self e E
    have he' : Separated E := ⟨fun a ha => he.1 a (Finset.mem_insert_of_mem ha),
      fun a ha b hb => he.2 a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)⟩
    have hs' : S ⊆ singles E := fun i hi => mem_singles.mpr fun a ha =>
      mem_singles.mp (hs hi) a (Finset.mem_insert_of_mem ha)
    let F (x : V → Bool) :=
      (∏ i ∈ S, g i (x i)) * ∏ a ∈ E, h a (x a.1) (x a.2)
    have inv (i : V) (hi : hit i e) (x : V → Bool) : F (toggle i x) = F x := by
      unfold F
      congr 1
      · refine Finset.prod_congr rfl fun k hk => ?_
        have hki : k ≠ i := by rintro rfl; exact mem_singles.mp (hs hk) e hm hi
        simp [toggle,hki]
      refine Finset.prod_congr rfl fun a ha => ?_
      have hn' : ¬hit i a := by
        intro hai
        have ht : touch e a := by unfold hit at hi hai; unfold touch; grind
        exact hn ((he.2 e hm a (Finset.mem_insert_of_mem ha) ht).symm ▸ ha)
      unfold hit at hn'
      push Not at hn'
      simp [toggle,hn'.1,hn'.2]
    have hprod (x : V → Bool) : (∏ i ∈ S, g i (x i)) *
        (∏ a ∈ insert e E, h a (x a.1) (x a.2)) = F x * h e (x e.1) (x e.2) := by
      rw [Finset.prod_insert hn]
      unfold F
      ring
    simp only [hprod]
    rw [pair_average _ _ (he.1 e hm) F (h e) (inv _ (Or.inl rfl)) (inv _ (Or.inr rfl))]
    unfold F
    rw [ih he' hs',Finset.prod_insert hn]
    ring

/-- Contraction of a tensor product over the computational basis. -/
lemma sum_blocks (E : Finset (V × V)) (he : Separated E)
    (g : V → Bool → ℂ) (h : V × V → Bool → Bool → ℂ) :
    (∑ x : V → Bool, (∏ i ∈ singles E, g i (x i)) * ∏ e ∈ E, h e (x e.1) (x e.2)) =
      (∏ i ∈ singles E, (g i false + g i true)) *
        ∏ e ∈ E, (h e false false + h e false true + h e true false + h e true true) := by
  have hc : (Fintype.card (V → Bool) : ℂ) =
      (∏ _i ∈ singles E, (2:ℂ)) * ∏ _e ∈ E, (4:ℂ) := by
    simpa [Fintype.card_fun,Fintype.card_bool,show (2:ℂ)*2=4 by norm_num] using split_prod (fun _ : V => (2 : ℂ)) he
  rw [block_average E (singles E) he (Finset.Subset.refl _) g h,hc,
    Finset.prod_div_distrib,Finset.prod_div_distrib]
  simp only [Finset.prod_const]
  field_simp

end QuantumXY.Qubit
end
end

section
-- QuantumXY.EnhancedBlocksCore
/-! A computational-basis state with complex two-site amplitudes. The
XY operator is evaluated by contracting a single oriented transition
01 → 10. Its reverse contributes the same real part. -/
noncomputable section
namespace QuantumXY.Qubit
open scoped ComplexConjugate
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Graph V}
  (m : Matching G) (z : V → ℂ) (A : V × V → Bool → Bool → ℂ)
  (loopless : ∀ i, G.q i i = 0) (hz : ∀ i, ‖z i‖ = 1)
  (hA : ∀ e ∈ m.edges, ‖A e false false‖^2 + ‖A e false true‖^2 +
    ‖A e true false‖^2 + ‖A e true true‖^2 = 1)

/-- The singletons carry the given phases. Each matching edge carries
its own normalized array, in the order fixed by the matching. -/
def enhancedState : State V :=
  WithLp.toLp 2 fun x => (∏ i ∈ singles m.edges, localOne z i (x i)) *
    ∏ e ∈ m.edges, A e (x e.1) (x e.2)

include loopless hz hA in
theorem enhanced_blocks : BlockProduct (enhancedState m z A) := by
  refine ⟨m.edges,localOne z,A,sep m loopless,?_,hA,fun _ => rfl⟩
  intro i _
  rw [local_one_sq hz,local_one_sq hz]
  norm_num

namespace Tensor

lemma square (a : ℂ) : conj a * a = ((‖a‖^2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]

/-- Every tensor product of normalized blocks is a unit vector. -/
theorem unit {ψ : State V} (h : BlockProduct ψ) : ‖ψ‖ = 1 := by
  obtain ⟨E,g,a,he,hg,ha,hψ⟩ := h
  have hn : (∑ x, conj (ψ x) * ψ x) = 1 := by
    let G (i : V) (b : Bool) := conj (g i b) * g i b
    let H (e : V × V) (b c : Bool) := conj (a e b c) * a e b c
    have hg' (i : V) (hi : i ∈ singles E) : G i false + G i true = 1 := by
      simp only [G,square,← Complex.ofReal_add,hg i hi,Complex.ofReal_one]
    have ha' (e : V × V) (hae : e ∈ E) :
        H e false false + H e false true + H e true false + H e true true = 1 := by
      simp only [H,square,← Complex.ofReal_add,ha e hae,Complex.ofReal_one]
    calc
      _ = ∑ x : V → Bool, (∏ i ∈ singles E, G i (x i)) * ∏ e ∈ E, H e (x e.1) (x e.2) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [hψ,map_mul,map_prod,G,H,Finset.prod_mul_distrib]
        ring
      _ = 1 := by
        rw [sum_blocks E he G H, Finset.prod_eq_one hg', Finset.prod_eq_one ha',one_mul]
  have hw : inner ℝ ψ ψ = 1 := by
    rw [PiLp.inner_apply]
    simpa only [Complex.re_sum,Complex.one_re,Complex.inner,mul_comm] using congrArg Complex.re hn
  rw [real_inner_self_eq_norm_sq] at hw
  nlinarith [norm_nonneg ψ]

def shift (i j k : V) (b : Bool) : Bool :=
  if k = j then !(if k = i then !b else b) else if k = i then !b else b

def mask (i j k : V) (b : Bool) : ℂ :=
  if k = i then (if b then 0 else 1) else if k = j then (if b then 1 else 0) else 1

def transition (i j : V) (ψ : State V) (x : V → Bool) : ℂ :=
  if x i = false ∧ x j = true then conj (ψ x) * ψ (flip i j x) else 0

omit [Fintype V] in
private lemma reverse (i j : V) : Function.Involutive (flip i j) := by
  intro x
  unfold flip
  rw [commute _ _ (toggle i x),twice j,twice i]

lemma pair_transition (ψ : State V) {i j : V} (hij : i ≠ j) :
    inner ℝ ψ ((operators V).pair ψ i j) = 4 * (∑ x, transition i j ψ x).re := by
  let T (x : V → Bool) := (transition i j ψ x).re
  have hr := Equiv.sum_comp (Function.Involutive.toPerm (flip i j) (reverse i j)) T
  change (∑ x, T (flip i j x)) = ∑ x, T x at hr
  have h (x : V → Bool) : inner ℝ (ψ x) ((operators V).pair ψ i j x) =
      2 * (T x + T (flip i j x)) := by
    rw [pair_bits ψ hij,real_inner_smul_right]
    unfold T transition
    rw [reverse i j x,show flip i j x i = !(x i) by simp [flip,toggle,hij],
      show flip i j x j = !(x j) by simp [flip,toggle,hij.symm]]
    cases hi : x i <;> cases hj : x j <;>
      simp [Shape.diff,hi,hj,Complex.inner,Complex.mul_re,Complex.conj_im]
    ring
  rw [PiLp.inner_apply,Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => h x),
    ← Finset.mul_sum,Finset.sum_add_distrib,hr,Complex.re_sum]
  change 2 * ((∑ x, T x) + ∑ x, T x) = 4 * ∑ x, T x
  ring

private lemma split_mask {i j : V} (hij : i ≠ j) (x : V → Bool) :
    (∏ k, mask i j k (x k)) = if x i = false ∧ x j = true then 1 else 0 := by
  by_cases hi : x i = false
  · by_cases hj : x j = true
    · rw [if_pos ⟨hi,hj⟩]
      refine Finset.prod_eq_one fun k _ => ?_
      by_cases h : k = i
      · simp [mask,h,hi]
      by_cases h' : k = j <;> simp [mask,h,h',hj,hij.symm]
    rw [if_neg (fun h => hj h.2)]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [mask,hij.symm,hj])
  rw [if_neg (fun h => hi h.1)]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [mask,hi])

def singleTerm (i j : V) (z : V → ℂ) (k : V) (b : Bool) :=
  mask i j k b * (conj (localOne z k b) * localOne z k (shift i j k b))

def pairTerm (i j : V) (A : V × V → Bool → Bool → ℂ) (e : V × V) (b c : Bool) :=
  (mask i j e.1 b * mask i j e.2 c) *
    (conj (A e b c) * A e (shift i j e.1 b) (shift i j e.2 c))

def singleVal (i j : V) (z : V → ℂ) (k : V) :=
  singleTerm i j z k false + singleTerm i j z k true

def pairVal (i j : V) (A : V × V → Bool → Bool → ℂ) (e : V × V) :=
  pairTerm i j A e false false + pairTerm i j A e false true +
    pairTerm i j A e true false + pairTerm i j A e true true

include loopless in
lemma contract {i j : V} (hij : i ≠ j) :
    inner ℝ (enhancedState m z A) ((operators V).pair (enhancedState m z A) i j) =
      4 * ((∏ k ∈ singles m.edges, singleVal i j z k) *
        ∏ e ∈ m.edges, pairVal i j A e).re := by
  rw [pair_transition _ hij]
  unfold singleVal pairVal
  rw [← sum_blocks _ (sep m loopless) (singleTerm i j z) (pairTerm i j A)]
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  have hw : transition i j (enhancedState m z A) x = (∏ k, mask i j k (x k)) *
      (conj (enhancedState m z A x) * enhancedState m z A (flip i j x)) := by
    rw [split_mask hij]
    unfold transition
    split <;> simp
  rw [hw, split_prod (fun k => mask i j k (x k)) (sep m loopless)]
  have he (y : V → Bool) : enhancedState m z A y =
      (∏ k ∈ singles m.edges, localOne z k (y k)) * ∏ e ∈ m.edges, A e (y e.1) (y e.2) := rfl
  have hs (k : V) : flip i j x k = shift i j k (x k) := rfl
  simp only [he,hs,singleTerm,pairTerm,map_mul,map_prod,Finset.prod_mul_distrib]
  ring

end Tensor

include loopless hz hA in
theorem enhanced_unit : ‖enhancedState m z A‖ = 1 :=
  Tensor.unit (enhanced_blocks m z A loopless hz hA)

end QuantumXY.Qubit
end
end

section
-- QuantumXY.EnhancedBlocks
/-! Exact XY contractions for arbitrary normalized pairs. On an external
edge, only the one-site coherences enter. On an internal edge, only the
two entries at 01 and 10 enter. -/
noncomputable section
namespace QuantumXY.Qubit
open scoped ComplexConjugate

namespace Tensor
variable {V : Type*} [DecidableEq V] {i j : V} {z : V → ℂ}
  {A : V × V → Bool → Bool → ℂ} {e : V × V}

private def entry (i j : V) (v : V → ℂ) (k : V) : ℂ :=
  if k = i then v i / 2 else if k = j then conj (v j) / 2 else 1

omit [DecidableEq V] in
private lemma local_forward (z : V → ℂ) (k : V) :
    conj (localOne z k false) * localOne z k true = z k / 2 := by
  simp only [localOne,Bool.false_eq_true,↓reduceIte,mul_one,Complex.conj_inv,Complex.conj_ofReal]
  rw [← mul_assoc,← mul_inv,← sq,← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  ring

private lemma single_away (hz : ∀ i, ‖z i‖ = 1) {k : V} (hi : k ≠ i) (hj : k ≠ j) :
    singleVal i j z k = 1 := by
  simp only [singleVal,singleTerm,mask,shift,hi,hj,↓reduceIte,one_mul,square,local_one_sq hz]
  norm_num

private lemma single_external (hij : i ≠ j) (hz : ∀ i, ‖z i‖ = 1)
    {v : V → ℂ} {k : V} (hk : z k = v k) :
    singleVal i j z k = entry i j v k := by
  by_cases hi : k = i
  · subst k
    simp [singleVal,singleTerm,mask,shift,entry,hij,local_forward,hk]
  by_cases hj : k = j
  · subst k
    simpa [singleVal,singleTerm,mask,shift,entry,hij.symm,hk,mul_comm,Complex.conj_ofNat]
      using congrArg (starRingEnd ℂ) (local_forward z j)
  rw [single_away hz hi hj]
  simp [entry,hi,hj]

private lemma pair_away (hn : ‖A e false false‖^2 + ‖A e false true‖^2 +
    ‖A e true false‖^2 + ‖A e true true‖^2 = 1)
    (hi : e.1 ≠ i) (hj : e.1 ≠ j) (hi' : e.2 ≠ i) (hj' : e.2 ≠ j) :
    pairVal i j A e = 1 := by
  simp only [pairVal,pairTerm,mask,shift,hi,hj,hi',hj',↓reduceIte,one_mul,square,
    ← Complex.ofReal_add,hn,Complex.ofReal_one]

private lemma pair_external (hij : i ≠ j) (he : e.1 ≠ e.2) (hf : e ≠ (i,j)) (hb : e ≠ (j,i))
    (hn : ‖A e false false‖^2 + ‖A e false true‖^2 +
      ‖A e true false‖^2 + ‖A e true true‖^2 = 1)
    {v : V → ℂ}
    (hl : conj (A e false false) * A e true false + conj (A e false true) * A e true true = v e.1 / 2)
    (hr : conj (A e false false) * A e false true + conj (A e true false) * A e true true = v e.2 / 2) :
    pairVal i j A e = entry i j v e.1 * entry i j v e.2 := by
  by_cases h : e.1 = i
  · have hi : e.2 ≠ i := fun t => he (h.trans t.symm)
    have hj : e.2 ≠ j := fun t => hf (Prod.ext h t)
    simpa [pairVal,pairTerm,mask,shift,entry,h,hij,hi,hj] using hl
  by_cases k : e.1 = j
  · have hi : e.2 ≠ i := fun t => hb (Prod.ext k t)
    have hj : e.2 ≠ j := fun t => he (k.trans t.symm)
    simpa [pairVal,pairTerm,mask,shift,entry,k,hij.symm,hi,hj,mul_comm,Complex.conj_ofNat]
      using congrArg (starRingEnd ℂ) hl
  by_cases h' : e.2 = i
  · simpa [pairVal,pairTerm,mask,shift,entry,h,k,h',hij] using hr
  by_cases k' : e.2 = j
  · simpa [pairVal,pairTerm,mask,shift,entry,h,k,k',hij.symm,mul_comm,Complex.conj_ofNat]
      using congrArg (starRingEnd ℂ) hr
  rw [pair_away hn h k h' k']
  simp [entry,h,k,h',k']

variable [Fintype V] {G : Graph V}

private lemma entry_prod (hij : i ≠ j) (v : V → ℂ) :
    4 * (∏ k, entry i j v k).re = inner ℝ (v i) (v j) := by
  have hj : j ∈ (Finset.univ : Finset V).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  have h (k : V) (hk : k ∈ Finset.univ.erase i) (hkj : k ≠ j) : entry i j v k = 1 := by
    simp [entry,hkj,(Finset.mem_erase.mp hk).1]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Finset.prod_eq_single_of_mem j hj h]
  simp [entry,hij.symm,Complex.inner,Complex.mul_re]
  ring

end Tensor

open Tensor
variable {V : Type*} [DecidableEq V] [Fintype V] {G : Graph V}
  (m : Matching G) (z : V → ℂ) (A : V × V → Bool → Bool → ℂ)
  (loopless : ∀ i, G.q i i = 0) (hz : ∀ i, ‖z i‖ = 1)
  (hA : ∀ e ∈ m.edges, ‖A e false false‖^2 + ‖A e false true‖^2 +
    ‖A e true false‖^2 + ‖A e true true‖^2 = 1)

include loopless hz hA in
theorem enhanced_external (v : V → ℂ)
    (hs : ∀ i ∈ singles m.edges, z i = v i)
    (hl : ∀ e ∈ m.edges, conj (A e false false) * A e true false +
      conj (A e false true) * A e true true = v e.1 / 2)
    (hr : ∀ e ∈ m.edges, conj (A e false false) * A e false true +
      conj (A e true false) * A e true true = v e.2 / 2)
    {i j : V} (hij : i ≠ j) (hf : m.flag i j = 0) :
    inner ℝ (enhancedState m z A) ((operators V).pair (enhancedState m z A) i j) =
      inner ℝ (v i) (v j) := by
  obtain ⟨hf,hb⟩ := (flags m).mp hf
  rw [contract m z A loopless hij,← entry_prod hij v,split_prod (entry i j v) (sep m loopless)]
  have hs' (k : V) (hk : k ∈ singles m.edges) := single_external hij hz (hs k hk)
  have he' (e : V × V) (he : e ∈ m.edges) := pair_external hij ((sep m loopless).1 e he)
    (fun h => hf (h ▸ he)) (fun h => hb (h ▸ he)) (hA e he) (hl e he) (hr e he)
  rw [Finset.prod_congr rfl hs',Finset.prod_congr rfl he']

include loopless hz hA in
theorem enhanced_internal {i j : V} (hij : i ≠ j)
    (hmem : (i,j) ∈ m.edges) :
    inner ℝ (enhancedState m z A) ((operators V).pair (enhancedState m z A) i j) =
      4 * (conj (A (i,j) false true) * A (i,j) true false).re := by
  have hs (k : V) (hk : k ∈ singles m.edges) : singleVal i j z k = 1 := by
    have hh := mem_singles.mp hk (i,j) hmem
    exact single_away hz (fun h => hh (Or.inl h.symm)) (fun h => hh (Or.inr h.symm))
  have he (e : V × V) (he : e ∈ m.edges) (hn : e ≠ (i,j)) : pairVal i j A e = 1 := by
    have ht : ¬ Refined.touch (i,j) e := fun h => hn (m.disjoint _ hmem _ he h).symm
    unfold Refined.touch at ht
    push Not at ht
    exact pair_away (hA e he) ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
  rw [contract m z A loopless hij,Finset.prod_eq_one hs,
    Finset.prod_eq_single_of_mem (i,j) hmem he,one_mul]
  simp [pairVal,pairTerm,mask,Tensor.shift,hij,hij.symm]

end QuantumXY.Qubit
end
end

section
-- QuantumXY.EnhancedPairCore
/-! A pure two-qubit block. The antisymmetric component uses a square root of the
product of the two azimuths. This choice cancels the interference terms in both
one-site coherences and in the internal edge energy. -/
noncomputable section
namespace QuantumXY.Qubit.Enhanced

open scoped ComplexConjugate

/-- Entries in computational basis order, with the first bit indexing the left site. -/
def block (a b c : ℝ) (z w : ℂ) : Bool → Bool → ℂ
  | false, false => a
  | false, true => b*w + c*Complex.sqrt (z*w)
  | true, false => b*z - c*Complex.sqrt (z*w)
  | true, true => a*(z*w)

private lemma unit_conj {z : ℂ} (hz : ‖z‖ = 1) : conj z*z = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
  norm_num

private lemma root_sq (x : ℂ) : Complex.sqrt x ^ 2 = x := by
  simp [Complex.sqrt]

variable {z w : ℂ}

private lemma root_unit (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖Complex.sqrt (z*w)‖ = 1 := by
  have he : ‖Complex.sqrt (z*w)‖ ^ 2 = 1 := by
    rw [← norm_pow, root_sq, norm_mul, hz, hw, one_mul]
  nlinarith [norm_nonneg (Complex.sqrt (z*w))]

private lemma root_mul (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    conj (Complex.sqrt (z*w))*(z*w) = Complex.sqrt (z*w) := by
  calc
    _ = conj (Complex.sqrt (z*w))*Complex.sqrt (z*w)*Complex.sqrt (z*w) := by
      rw [mul_assoc, ← sq, root_sq]
    _ = _ := by rw [unit_conj (root_unit hz hw), one_mul]

private lemma cross (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    conj w*Complex.sqrt (z*w) = conj (Complex.sqrt (z*w))*z := by
  calc
    _ = conj w*(conj (Complex.sqrt (z*w))*(z*w)) := by rw [root_mul hz hw]
    _ = conj (Complex.sqrt (z*w))*z*(conj w*w) := by ring
    _ = _ := by rw [unit_conj hw, mul_one]

variable (a b c : ℝ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
include hz hw

lemma block_norm :
    ‖block a b c z w false false‖^2 + ‖block a b c z w false true‖^2 +
    ‖block a b c z w true false‖^2 + ‖block a b c z w true true‖^2 =
    2*(a^2+b^2+c^2) := by
  have h := cross hw hz
  rw [mul_comm w z] at h
  have hp : conj (z*w)*(z*w) = 1 := unit_conj (by rw [norm_mul, hz, hw, one_mul])
  rw [map_mul] at hp
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
    block, map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  let r := Complex.sqrt (z*w)
  calc
    _ = (a:ℂ)^2*(1+conj z*conj w*(z*w)) + (b:ℂ)^2*(conj w*w+conj z*z) +
        2*(c:ℂ)^2*(conj r*r) + b*(c:ℂ)*((conj w*r-conj r*z)+(conj r*w-conj z*r)) := by
          unfold r
          ring
    _ = _ := by
      unfold r
      rw [hp, unit_conj hw, unit_conj hz, unit_conj (root_unit hz hw), cross hz hw, h]
      ring

lemma block_left :
    conj (block a b c z w false false)*block a b c z w true false +
    conj (block a b c z w false true)*block a b c z w true true = (↑(2*a*b) : ℂ)*z := by
  simp only [block, map_add, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_ofNat]
  let r := Complex.sqrt (z*w)
  calc
    _ = (a:ℂ)*b*z*(1+conj w*w) + (a:ℂ)*c*(conj r*(z*w)-r) := by unfold r; ring
    _ = _ := by unfold r; rw [unit_conj hw, root_mul hz hw]; ring

lemma block_right :
    conj (block a b c z w false false)*block a b c z w false true +
    conj (block a b c z w true false)*block a b c z w true true = (↑(2*a*b) : ℂ)*w := by
  simp only [block, map_sub, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_ofNat]
  let r := Complex.sqrt (z*w)
  calc
    _ = (a:ℂ)*b*w*(1+conj z*z) - (a:ℂ)*c*(conj r*(z*w)-r) := by unfold r; ring
    _ = _ := by unfold r; rw [unit_conj hz, root_mul hz hw]; ring

lemma block_inner :
    -4*(conj (block a b c z w false true)*block a b c z w true false).re =
    4*b^2*(-(conj z*w).re)+4*c^2 := by
  have he : conj (block a b c z w false true)*block a b c z w true false =
      (b:ℂ)^2*(conj w*z)-(c:ℂ)^2 := by
    simp only [block, map_add, map_mul, Complex.conj_ofReal]
    let r := Complex.sqrt (z*w)
    calc
      _ = (b:ℂ)^2*(conj w*z)-(c:ℂ)^2*(conj r*r) + (b:ℂ)*c*(conj r*z-conj w*r) := by
        unfold r
        ring
      _ = _ := by unfold r; rw [unit_conj (root_unit hz hw), cross hz hw]; ring
  rw [he, ← Complex.ofReal_pow, ← Complex.ofReal_pow]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  ring

end QuantumXY.Qubit.Enhanced
end
end

section
-- QuantumXY.EnhancedPair
/-! On each matched edge the observed angle selects one of three pure blocks.
Their one-site coherences agree exactly, independently of this selection. -/
noncomputable section
namespace QuantumXY.Qubit.Enhanced
open scoped ComplexConjugate
open QuantumXY.Refined

/-- Select the largest exact internal reward, breaking ties in decreasing order of b. -/
def choose (k : Fin 270) (D : ℝ) : ℝ :=
  if max (mixGain k ((k.val:ℝ)/2000) D) (mixGain k 0 D) ≤ boostK k*|D| then
    (k.val:ℝ)/1000
  else if mixGain k 0 D ≤ mixGain k ((k.val:ℝ)/2000) D then
    (k.val:ℝ)/2000
  else 0

lemma choose_bounds (k : Fin 270) (D : ℝ) :
    0 ≤ choose k D ∧ choose k D ≤ (k.val:ℝ)/1000 := by
  have hk := (menu_bounds k).1
  unfold choose
  split_ifs <;> constructor <;> linarith

lemma choose_gain (k : Fin 270) (D : ℝ) :
    mixGain k (choose k D) D = tentGain k D := by
  unfold choose tentGain
  split
  · next h => rw [mixGain_self, max_eq_left h]
  · next h =>
      rw [max_eq_right (le_of_not_ge h)]
      split
      · next h' => rw [max_eq_left h']
      · next h' => rw [max_eq_right (le_of_not_ge h')]

private def base (k : Fin 270) (b : ℝ) : ℝ := √(mixRate k b/(4*(1+b^2)))
private def signed (b D : ℝ) : ℝ := if 0 ≤ D then b else -b
private def lo (k : Fin 270) (b D : ℝ) : ℝ := base k b * (1-signed b D)
private def hi (k : Fin 270) (b D : ℝ) : ℝ := base k b * (1+signed b D)
private def anti (k : Fin 270) (b : ℝ) : ℝ := √((1-mixRate k b)/2)

variable (k : Fin 270) {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ (k.val:ℝ)/1000)

include hb hu in
private lemma base_sq : base k b ^ 2 = mixRate k b/(4*(1+b^2)) := by
  have hm := (mixRate_bounds k hb hu).1
  exact Real.sq_sqrt (by positivity)

include hb hu in
private lemma anti_sq : anti k b ^ 2 = (1-mixRate k b)/2 := by
  have hm := sub_nonneg.mpr (mixRate_bounds k hb hu).2
  exact Real.sq_sqrt (by positivity)

include hb hu in
private lemma normalize (D : ℝ) :
    2*(lo k b D ^ 2 + hi k b D ^ 2 + anti k b ^ 2) = 1 := by
  rw [lo, hi, mul_pow, mul_pow, base_sq k hb hu, anti_sq k hb hu]
  unfold signed
  split <;> field_simp <;> ring

include hb hu in
private lemma retain (D : ℝ) :
    2*lo k b D*hi k b D = (1-lossK k)/2 := by
  have hm := (menu_bounds k).2
  have hn : 0 < 1-b^2 := by nlinarith
  calc
    _ = 2*base k b ^ 2*(1-b^2) := by
      unfold lo hi signed
      split <;> ring
    _ = _ := by
      rw [base_sq k hb hu, mixRate]
      field_simp
      ring

include hb hu in
private lemma reward (D : ℝ) :
    4*hi k b D ^ 2*D + 4*anti k b ^ 2 = D + mixGain k b D := by
  rw [hi, mul_pow, base_sq k hb hu, anti_sq k hb hu, mixGain]
  unfold signed
  split
  · next h => rw [abs_of_nonneg h]; field_simp; ring
  · next h => rw [abs_of_neg (lt_of_not_ge h)]; field_simp; ring

/-- A normalized coherent superposition with common contraction on both sites. -/
def pair (z w : ℂ) : Bool → Bool → ℂ :=
  let D := -(conj z*w).re
  let t := choose k D
  block (lo k t D) (hi k t D) (anti k t) z w

variable {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
include hz hw

theorem pair_unit :
    ‖pair k z w false false‖^2 + ‖pair k z w false true‖^2 +
    ‖pair k z w true false‖^2 + ‖pair k z w true true‖^2 = 1 := by
  obtain ⟨hl,hh⟩ := choose_bounds k (-(conj z*w).re)
  simp only [pair]
  rw [block_norm _ _ _ hz hw, normalize k hl hh]

theorem pair_left :
    conj (pair k z w false false)*pair k z w true false +
    conj (pair k z w false true)*pair k z w true true = ((1-lossK k:ℝ):ℂ)*z/2 := by
  obtain ⟨hl,hh⟩ := choose_bounds k (-(conj z*w).re)
  simp only [pair]
  rw [block_left _ _ _ hz hw, retain k hl hh, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

theorem pair_right :
    conj (pair k z w false false)*pair k z w false true +
    conj (pair k z w true false)*pair k z w true true = ((1-lossK k:ℝ):ℂ)*w/2 := by
  obtain ⟨hl,hh⟩ := choose_bounds k (-(conj z*w).re)
  simp only [pair]
  rw [block_right _ _ _ hz hw, retain k hl hh, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

theorem pair_inner :
    -4*(conj (pair k z w false true)*pair k z w true false).re =
    -(conj z*w).re + tentGain k (-(conj z*w).re) := by
  obtain ⟨hl,hh⟩ := choose_bounds k (-(conj z*w).re)
  simp only [pair]
  rw [block_inner _ _ _ hz hw, reward k hl hh, choose_gain]

end QuantumXY.Qubit.Enhanced
end
end

section
-- QuantumXY.PartialPair
/-! Exact amplitudes for the planar branch. The SDP fixes the attenuation
before sampling. The sampled angle then selects the pure two-site state.
The one-site coherences are independent of this last choice. -/
noncomputable section
namespace QuantumXY.Qubit
open Matching
open scoped ComplexConjugate

variable {V R : Type*} [Fintype V] [NormedAddCommGroup R] [InnerProductSpace ℝ R]
  (G : Graph V) (m : Matching G) (v : V → R) (z : V → ℂ)

def pairedArray (e : V × V) : Bool → Bool → ℂ :=
  Enhanced.pair (chosen G v e.1 e.2) (z e.1) (z e.2)

private lemma array_unit (hz : ∀ i, ‖z i‖ = 1) (e : V × V) (_ : e ∈ m.edges) :
    ‖pairedArray G v z e false false‖^2 + ‖pairedArray G v z e false true‖^2 +
    ‖pairedArray G v z e true false‖^2 + ‖pairedArray G v z e true true‖^2 = 1 :=
  Enhanced.pair_unit (chosen G v e.1 e.2) (hz e.1) (hz e.2)

private def polarization (i : V) : ℂ := (1-m.localLoss v i) • z i

private lemma endpoints (loopless : ∀ i, G.q i i = 0)
    (e : V × V) (he : e ∈ m.edges) :
    m.localLoss v e.1 = pairLoss G v e.1 e.2 ∧
    m.localLoss v e.2 = pairLoss G v e.1 e.2 := by
  have hf : m.flag e.1 e.2 = 1 :=
    (m.capacity loopless _ _).resolve_left (fun h => ((flags m).mp h).1 he)
  exact ⟨m.localLoss_eq v _ _ hf,
    (m.localLoss_eq v _ _ ((m.symm _ _).trans hf)).trans (pairLoss_symm G v _ _)⟩

private lemma array_left (loopless : ∀ i, G.q i i = 0) (hz : ∀ i, ‖z i‖ = 1)
    (e : V × V) (he : e ∈ m.edges) :
    conj (pairedArray G v z e false false)*pairedArray G v z e true false +
    conj (pairedArray G v z e false true)*pairedArray G v z e true true =
    polarization G m v z e.1 / 2 := by
  rw [polarization, Complex.real_smul, (endpoints G m v loopless e he).1]
  exact Enhanced.pair_left (chosen G v e.1 e.2) (hz e.1) (hz e.2)

private lemma array_right (loopless : ∀ i, G.q i i = 0) (hz : ∀ i, ‖z i‖ = 1)
    (e : V × V) (he : e ∈ m.edges) :
    conj (pairedArray G v z e false false)*pairedArray G v z e false true +
    conj (pairedArray G v z e true false)*pairedArray G v z e true true =
    polarization G m v z e.2 / 2 := by
  rw [polarization, Complex.real_smul, (endpoints G m v loopless e he).2]
  exact Enhanced.pair_right (chosen G v e.1 e.2) (hz e.1) (hz e.2)

variable [DecidableEq V]

private lemma singles_polarization (i : V) (hi : i ∈ singles m.edges) :
    z i = polarization G m v z i := by
  have hf (j : V) : m.flag i j = 0 :=
    (flags m).mpr ⟨fun he => mem_singles.mp hi (i,j) he (Or.inl rfl),
      fun he => mem_singles.mp hi (j,i) he (Or.inr rfl)⟩
  simp [polarization, localLoss, hf]

/-- The state prepared from one common draw of planar directions. -/
def pairedState : State V := enhancedState m z (pairedArray G v z)

theorem paired_unit (loopless : ∀ i, G.q i i = 0)
    {z : V → ℂ} (hz : ∀ i, ‖z i‖ = 1) : ‖pairedState G m v z‖ = 1 :=
  enhanced_unit m z _ loopless hz (array_unit G m v z hz)

theorem paired_blocks (loopless : ∀ i, G.q i i = 0)
    {z : V → ℂ} (hz : ∀ i, ‖z i‖ = 1) : BlockProduct (pairedState G m v z) :=
  enhanced_blocks m z _ loopless hz (array_unit G m v z hz)

private lemma inside (loopless : ∀ i, G.q i i = 0) (hz : ∀ i, ‖z i‖ = 1)
    {i j : V} (hij : i ≠ j) (he : (i,j) ∈ m.edges) :
    -inner ℝ (pairedState G m v z) ((operators V).pair (pairedState G m v z) i j) =
      cosine z i j + Refined.tentGain (chosen G v i j) (cosine z i j) := by
  have hc : cosine z i j = -(conj (z i)*z j).re := by rw [cosine, Complex.inner, mul_comm]
  unfold pairedState
  rw [enhanced_internal m z _ loopless hz (array_unit G m v z hz) hij he, ← neg_mul, hc]
  exact Enhanced.pair_inner (chosen G v i j) (hz i) (hz j)

/-- Every realization has the predicted pointwise energy. Matched edges
use the internal reward even if the matching stores the opposite orientation. -/
theorem paired_energy (loopless : ∀ i, G.q i i = 0) (hz : ∀ i, ‖z i‖ = 1)
    {i j : V} (hij : i ≠ j) :
    let ψ := pairedState G m v z
    1 - inner ℝ ψ ((operators V).pair ψ i j) = planarValue m v z i j := by
  dsimp only
  unfold planarValue retain
  by_cases hf : m.flag i j = 0
  · have hf' := (m.symm j i).trans hf
    unfold pairedState
    rw [enhanced_external m z _ loopless hz (array_unit G m v z hz)
      (polarization G m v z) (singles_polarization G m v z) (array_left G m v z loopless hz)
      (array_right G m v z loopless hz) hij hf]
    unfold polarization outerLoss cosine
    rw [real_inner_smul_left, real_inner_smul_right, hf, hf']
    ring
  have hm := (m.capacity loopless i j).resolve_left hf
  rw [m.outerLoss_zero v i j hm, m.outerLoss_zero v j i ((m.symm j i).trans hm), hm, sub_eq_add_neg]
  rcases m.incident i j hf with he | he
  · rw [inside G m v z loopless hz hij he]
    ring
  have hs (ψ : State V) : (operators V).pair ψ i j = (operators V).pair ψ j i := by
    rw [Pauli.pair, Pauli.pair, (operators V).xx hij, (operators V).yy hij]
  have hc : cosine z j i = cosine z i j := by unfold cosine; rw [real_inner_comm]
  rw [hs, inside G m v z loopless hz hij.symm he, chosen_symm G v j i, hc]
  ring

end QuantumXY.Qubit
end
end

section
-- QuantumXY.RawEnergy
/-! The unnormalized Hamiltonian. Each ordered pair has half the supplied
weight. The padding error estimate is uniform over the unit sphere. -/
noncomputable section
namespace QuantumXY.Weights
open MeasureTheory Qubit
variable {V : Type*} [Fintype V] [DecidableEq V] (W : Weights V)

theorem zero_energy (h : W.total = 0) (ψ : State V) : W.energy ψ = 0 := by
  simp [energy,operator,W.zero_weights h]

def edge (ψ : State V) (i j : V) := 1 - inner ℝ ψ ((operators V).pair ψ i j)

theorem energy_sum {ψ : State V} (hψ : ‖ψ‖ = 1) :
    2 * W.energy ψ = ∑ e : V × V, W.w e.1 e.2 * edge ψ e.1 e.2 := by
  simp only [energy,operator,inner_sum,real_inner_smul_right,inner_sub_right,
    real_inner_self_eq_norm_sq,hψ,one_pow,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mul_assoc,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

lemma edge_bound {ψ : State V} (hψ : ‖ψ‖ = 1) (i j : V) : |edge ψ i j| ≤ 3 := by
  let P := operators V
  have hx (k : V) : ‖P.X k ψ‖ = 1 := by
    have h := P.isoX k ψ ψ
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hψ] at h
    nlinarith [norm_nonneg (P.X k ψ)]
  have hy (k : V) : ‖P.Y k ψ‖ = 1 := by
    have h := P.isoY k ψ ψ
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hψ] at h
    nlinarith [norm_nonneg (P.Y k ψ)]
  have h := abs_real_inner_le_norm (P.X i ψ) (P.X j ψ)
  have k := abs_real_inner_le_norm (P.Y i ψ) (P.Y j ψ)
  rw [hx,hx,abs_le] at h
  rw [hy,hy,abs_le] at k
  change |1 - inner ℝ ψ (P.pair ψ i j)| ≤ 3
  rw [Pauli.pair,inner_add_right,← P.adjX,← P.adjY,abs_le]
  constructor <;> linarith

theorem padding_error {G : Graph V}
    (scale : ∀ e : V × V, W.padded.total * Refined.weight G e = W.padded.w e.1 e.2)
    {ψ : State V} (hψ : ‖ψ‖ = 1) :
    |W.padded.total * G.arc (edge ψ) - 2*W.energy ψ| ≤ 3*W.padded.total / 10^8 := by
  rw [Refined.arc_sum,Finset.mul_sum,W.energy_sum hψ,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ e : V × V, 3 * W.extra e.1 e.2 := by
      refine Finset.sum_le_sum fun e _ => ?_
      rw [← mul_assoc,scale,← sub_mul]
      change |(W.w e.1 e.2 + W.extra e.1 e.2 - W.w e.1 e.2) * _| ≤ _
      rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (W.extra_nonneg _ _),mul_comm]
      exact mul_le_mul_of_nonneg_right (edge_bound hψ _ _) (W.extra_nonneg _ _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith only [W.budget,W.total_le]

lemma planar_sum {G : Graph V} (b : Matching G) (v : V → EuclideanSpace ℝ V)
    (loopless : ∀ i, G.q i i = 0)
    {z : V → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    2 * W.energy (pairedState G b v z) =
      ∑ e : V × V, W.w e.1 e.2 * planarValue b v z e.1 e.2 := by
  rw [W.energy_sum (paired_unit G b v loopless hz)]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i,j⟩ _
  by_cases he : i = j
  · subst j
    simp [W.diag]
  exact congrArg (W.w i j * ·) (paired_energy G b v z loopless hz he)

theorem integrable {G : Graph V} (b : Matching G) (loopless : ∀ i, G.q i i = 0)
    {v : V → EuclideanSpace ℝ V} (hv : ∀ i, ‖v i‖ = 1) :
    Integrable (fun g => W.energy (pairedState G b v (Gaussian.draw v g)))
      (Gaussian.source V) := by
  have hp := Gaussian.moments G hv
  have hi : Integrable (fun g => ∑ e : V × V,
      W.w e.1 e.2 * planarValue b v (Gaussian.draw v g) e.1 e.2) (Gaussian.source V) :=
    integrable_finsetSum _ (fun e _ => (avg_integrable b hp e.1 e.2).const_mul _)
  refine (hi.const_mul (1/2:ℝ)).congr (Filter.Eventually.of_forall fun g => ?_)
  beta_reduce
  rw [← W.planar_sum b v loopless (Gaussian.draw_unit g)]
  ring

end QuantumXY.Weights
end
end

section
-- QuantumXY.BellState
/-! A pure state for the maximum-weight matching. Choose opposite phases
on each matched edge. Every edge of positive weight meets the matching, so
we can take a fixed planar qubit at any unmatched site. -/
noncomputable section
namespace QuantumXY.Qubit
open Refined
variable {V : Type*} [Fintype V] {G : Graph V} (m : Matching G)

def bellShape (V : Type*) : Shape V where
  low _ := 0
  high _ := Real.sqrt 2
  unit _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

open Classical in
def coloring (i : V) : ℂ := if ∃ j, (i,j) ∈ m.edges then 1 else -1

lemma color_unit (i : V) : ‖coloring m i‖ = 1 := by
  unfold coloring
  split <;> simp

lemma opposite (loopless : ∀ i, G.q i i = 0) {i j : V} (h : (i,j) ∈ m.edges) :
    cosine (coloring m) i j = 1 := by
  have hn : ¬∃ k, (j,k) ∈ m.edges := by
    rintro ⟨k,hk⟩
    have hh := m.disjoint (i,j) h (j,k) hk (Or.inr (Or.inl rfl))
    have he : i = j := congrArg Prod.fst hh
    subst j
    have hi := m.pos (i,i) h
    simp [weight,loopless] at hi
  unfold cosine coloring
  rw [if_pos (show ∃ k, (i,k) ∈ m.edges from ⟨j,h⟩),if_neg hn]
  norm_num

lemma maximal (hmax : ∀ d : Matching G, d.mass ≤ m.mass)
    {i j : V} (hp : 0 < weight G (i,j)) : ∃ e ∈ m.edges, touch (i,j) e := by
  classical
  by_contra! h
  have hn : (i,j) ∉ m.edges := fun he => h (i,j) he (Or.inl rfl)
  let d : Matching G := {
    edges := insert (i,j) m.edges
    pos := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact hp
      exact m.pos e he'
    disjoint := by
      intro e he f hf ht
      rcases Finset.mem_insert.mp he with rfl | he'
      · rcases Finset.mem_insert.mp hf with rfl | hf'
        · rfl
        exact (h f hf' ht).elim
      rcases Finset.mem_insert.mp hf with rfl | hf'
      · exact (h e he' (by unfold touch at ht ⊢; grind)).elim
      exact m.disjoint e he' f hf' ht }
  have hh := hmax d
  simp only [Matching.mass,Matching.profit,d,Finset.sum_insert hn] at hh
  linarith

lemma bell_gain (loopless : ∀ i, G.q i i = 0) (hmax : ∀ d : Matching G, d.mass ≤ m.mass)
    {i j : V} (hp : 0 < weight G (i,j)) :
    cosine (coloring m) i j * (∏ e ∈ m.edges, (bellShape V).gain i j e) = 2*m.flag i j := by
  have hij : i ≠ j := by
    intro he
    subst j
    simp [weight,loopless] at hp
  rcases m.capacity loopless i j with h | h
  · have hb : ∀ e, (bellShape V).low e * (bellShape V).high e = 0 := by simp [bellShape]
    rw [Shape.external m loopless _ hij h hb,h,mul_zero]
    obtain ⟨e,he,ht⟩ := maximal m hmax hp
    have hh : hit i e ∨ hit j e := by unfold hit; unfold touch at ht; grind
    rcases hh with hi | hj
    · rw [degree_hit m loopless he hi]
      ring
    rw [degree_hit m loopless he hj]
    ring
  have hh : m.flag i j ≠ 0 := by rw [h]; norm_num
  have hc : cosine (coloring m) i j = 1 := by
    rcases m.incident i j hh with hk | hk
    · exact opposite m loopless hk
    rw [show cosine (coloring m) i j = cosine (coloring m) j i by unfold cosine; rw [real_inner_comm]]
    exact opposite m loopless hk
  have he : ∀ e, (bellShape V).high e ^ 2 = 2 := fun _ => Real.sq_sqrt (by norm_num)
  rw [Shape.internal m _ hh (he _) (he _),hc,h,one_mul,mul_one]

variable [DecidableEq V]

def bellState := (bellShape V).state m (coloring m)

theorem bell_unit (loopless : ∀ i, G.q i i = 0) : ‖bellState m‖ = 1 :=
  Shape.state_unit _ m loopless (color_unit m)

theorem bell_energy (loopless : ∀ i, G.q i i = 0) (hmax : ∀ d : Matching G, d.mass ≤ m.mass)
    {i j : V} (hp : 0 < weight G (i,j)) :
    1 - inner ℝ (bellState m) ((operators V).pair (bellState m) i j) = 1 + 2*m.flag i j := by
  have hij : i ≠ j := by
    intro he
    subst j
    simp [weight,loopless] at hp
  rw [bellState,Shape.pair_expectation _ m loopless (color_unit m) hij,sub_neg_eq_add,
    bell_gain m loopless hmax hp]

end QuantumXY.Qubit
end
end

section
-- QuantumXY
/-! # A comparison theorem for the antiferromagnetic quantum XY Hamiltonian

The model is I − XX − YY. The article proves the 0.745 bound in
`Weights.finite_guarantee` and `Weights.zero_output`. The theorem
`Weights.from_matrix` accepts a rational factor of a weak matrix solution. -/
noncomputable section
namespace QuantumXY.Pauli
variable {V H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P : Pauli V H)

/-- The Gram realization in the real Hilbert direct sum H ⊕ H. -/
def vectors (ψ : H) (i : V) : WithLp 2 (H × H) :=
  (Real.sqrt 2 / 2) • WithLp.toLp 2 (P.X i ψ, P.Y i ψ)

lemma gram (ψ : H) : P.Gram ψ (P.vectors ψ) := by
  intro i j
  have h : 2 * (Real.sqrt 2/2) * (Real.sqrt 2/2) = 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold vectors
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_assoc,
    h, one_mul, WithLp.prod_inner_apply]

variable [Fintype V] (G : Graph V)

/-- Normalized energy of the input vector for I − XX − YY. -/
def xyEnergy (ψ : H) : ℝ := G.arc fun i j => 1 - inner ℝ ψ (P.pair ψ i j)

end QuantumXY.Pauli

noncomputable section
namespace QuantumXY.Qubit

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Graph V)

/-- The normalized operator I − XX − YY averaged over edges. -/
def hamiltonian (ψ : State V) : State V :=
  ∑ i, G.μ i • ∑ j, G.q i j • (ψ - (X i (X j ψ) + Y i (Y j ψ)))

theorem expectation {ψ : State V} (hψ : ‖ψ‖ = 1) :
    inner ℝ ψ (hamiltonian G ψ) = (operators V).xyEnergy G ψ := by
  simp only [hamiltonian,inner_sum,real_inner_smul_right,inner_sub_right,
    real_inner_self_eq_norm_sq,hψ,one_pow]
  rfl

private lemma compare_pair (hμ : ∀ i, 0 < G.μ i) (loopless : ∀ i, G.q i i = 0)
    {v : V → EuclideanSpace ℝ V} (hv : G.Primal v (1/10^22)) (a b : Matching G)
    (ha : ∀ d : Matching G, d.mass ≤ a.mass)
    (hb : ∀ d : Matching G, d.profit (Matching.net G v) ≤ b.profit (Matching.net G v))
    (ψ : State V) (hψ : ‖ψ‖ = 1) :
    745/1000 * inner ℝ ψ (hamiltonian G ψ) ≤
      (1-Refined.c)*b.energy v + Refined.c*(1+2*a.mass) - 1/10^6 := by
  let P := operators V
  obtain ⟨g,_,hinner⟩ := Graph.compress (P.vectors ψ)
  have hg : P.Gram ψ g := by
    intro i j
    rw [hinner]
    exact P.gram ψ i j
  have he : P.xyEnergy G ψ = G.energy g := by
    unfold Pauli.xyEnergy Graph.energy
    simp only [P.expectation hg,neg_mul,sub_neg_eq_add,Graph.arc_add,Graph.arc_const,Graph.arc_mul]
  rw [expectation G hψ]
  change 745/1000 * P.xyEnergy G ψ ≤ _
  rw [he]
  exact Refined.global_gain Refined.uniform P G hμ loopless hψ hg hv a b ha hb

omit [DecidableEq V] in
private lemma positive_congr {f g : V → V → ℝ}
    (h : ∀ i j, 0 < Refined.weight G (i,j) → f i j = g i j) :
    G.arc f = G.arc g := by
  rw [Refined.arc_sum,Refined.arc_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i,j⟩ _
  rcases (Refined.weight_nonneg G (i,j)).eq_or_lt with he | he
  · rw [← he,zero_mul,zero_mul]
  exact congrArg (Refined.weight G (i,j) * ·) (h i j he)

theorem bell_expectation (a : Matching G) (loopless : ∀ i, G.q i i = 0)
    (ha : ∀ d : Matching G, d.mass ≤ a.mass) :
    inner ℝ (bellState a) (hamiltonian G (bellState a)) = 1+2*a.mass := by
  rw [expectation G (bell_unit a loopless)]
  have he : (operators V).xyEnergy G (bellState a) = G.arc (fun i j => 1+2*a.flag i j) :=
    positive_congr G (fun _ _ hp => bell_energy a loopless ha hp)
  rw [he,Graph.arc_add,Graph.arc_const,Graph.arc_mul,Matching.mass,
    a.profit_eq (f := fun _ _ => 1) (fun _ _ => rfl)]
  simp only [mul_one]

theorem partial_expectation (b : Matching G) (v : V → EuclideanSpace ℝ V)
    (loopless : ∀ i, G.q i i = 0)
    {z : V → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    inner ℝ (pairedState G b v z) (hamiltonian G (pairedState G b v z)) =
      G.arc (planarValue b v z) := by
  rw [expectation G (paired_unit G b v loopless hz)]
  apply positive_congr
  intro i j hp
  have hij : i ≠ j := by
    intro he
    subst j
    simp [Refined.weight,loopless] at hp
  exact paired_energy G b v z loopless hz hij

open MeasureTheory

/-- Energy of a physical state in units of total edge weight. -/
def value (ψ : State V) : ℝ := inner ℝ ψ (hamiltonian G ψ)

variable {v : V → EuclideanSpace ℝ V}

/-- A common complex Gaussian is sampled once, after choosing the matching. -/
def rounded (b : Matching G) (v : V → EuclideanSpace ℝ V) (g : V → ℂ) : State V :=
  pairedState G b v (Gaussian.draw v g)

theorem rounded_unit (b : Matching G) (loopless : ∀ i, G.q i i = 0)
    (g : V → ℂ) : ‖rounded G b v g‖ = 1 :=
  paired_unit G b v loopless (Gaussian.draw_unit g)

end QuantumXY.Qubit

noncomputable section
namespace QuantumXY.Weights
open MeasureTheory Qubit
variable {V : Type*} [Fintype V] [DecidableEq V] (W : Weights V) {G : Graph V}

private lemma transfer
    (scale : ∀ e : V × V, W.padded.total * Refined.weight G e = W.padded.w e.1 e.2)
    {ψ : State V} (hψ : ‖ψ‖ = 1) :
    |W.padded.total * value G ψ - 2*W.energy ψ| ≤ 3*W.padded.total / 10^8 := by
  rw [value,expectation G hψ]
  exact W.padding_error scale hψ

end QuantumXY.Weights

noncomputable section
namespace QuantumXY.Qubit
open MeasureTheory
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Graph V)
  (v : V → EuclideanSpace ℝ V) (a b : Matching G) (book : Grid.Book V)

/-- Independent words index one table at each site. A separate 24-bit
word chooses the branch. All decisions about the matchings precede the draw. -/
def run (x : V → Grid.Letter V) (w : Dyadic.Word 24) : State V :=
  if w.val < 603980 then bellState a else rounded G b v (Grid.input book x)

theorem run_unit (loopless : ∀ i, G.q i i = 0)
    (x : V → Grid.Letter V) (w : Dyadic.Word 24) :
    ‖run G v a b book x w‖ = 1 := by
  unfold run
  split
  · exact bell_unit a loopless
  exact rounded_unit G b loopless _

/-- Every realization is a product of local unit amplitudes on a partition
of the register into singleton and two-site blocks. -/
theorem run_product (loopless : ∀ i, G.q i i = 0)
    (x : V → Grid.Letter V) (w : Dyadic.Word 24) :
    BlockProduct (run G v a b book x w) := by
  unfold run
  split
  · exact Shape.blocks (bellShape V) a loopless (color_unit a)
  exact paired_blocks G b v loopless (Gaussian.draw_unit _)

def meanRun (f : State V → ℝ) :=
  ∫ x, ∫ w, f (run G v a b book x w) ∂Dyadic.fair 24 ∂Grid.seeds V

theorem split_run (f : State V → ℝ) :
    meanRun G v a b book f =
      (1-Dyadic.prob) * (∫ x, f (rounded G b v (Grid.input book x)) ∂Grid.seeds V) +
        Dyadic.prob * f (bellState a) := by
  have he (x : V → Grid.Letter V) :
      (∫ w, f (run G v a b book x w) ∂Dyadic.fair 24) =
        (1-Dyadic.prob)*f (rounded G b v (Grid.input book x)) +
          Dyadic.prob*f (bellState a) := by
    simp only [run,apply_ite f]
    exact Dyadic.mix24 _ _
  unfold meanRun
  simp_rw [he]
  rw [integral_add Integrable.of_finite (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul]

private lemma value_le {ψ : State V} (hψ : ‖ψ‖ = 1) : value G ψ ≤ 3 := by
  rw [value,expectation G hψ,← G.arc_const 3]
  exact G.arc_mono fun i j => (abs_le.mp (Weights.edge_bound hψ i j)).2

/-- The roundoff in the two moments and the last 24-bit choice still
leave a uniform margin on the normalized graph. -/
theorem finite_bound (hμ : ∀ i, 0 < G.μ i) (loopless : ∀ i, G.q i i = 0)
    (hv : G.Primal v (1/10^22)) (hc : Grid.Law book)
    (ha : ∀ d : Matching G, d.mass ≤ a.mass)
    (hb : ∀ d : Matching G, d.profit (Matching.net G v) ≤ b.profit (Matching.net G v))
    (ψ : State V) (hψ : ‖ψ‖ = 1) :
    745/1000 * value G ψ ≤ meanRun G v a b book (value G) - 5/10^7 := by
  have hs := compare_pair G hμ loopless hv a b ha hb ψ hψ
  let f := fun x => value G (rounded G b v (Grid.input book x))
  have hl : b.energy v - 2/10^7 ≤ ∫ x, f x ∂Grid.seeds V := by
    have he : f = fun x => G.arc (planarValue b v (Gaussian.draw v (Grid.input book x))) :=
      funext fun _ => partial_expectation G b v loopless (Gaussian.draw_unit _)
    rw [he]
    exact average_lower b loopless (Grid.moments G hc hv.1)
  have hu : (∫ x, f x ∂Grid.seeds V) ≤ 3 := by
    have hh := integral_mono (μ := Grid.seeds V) (f := f) Integrable.of_finite
      (integrable_const 3) (fun x => value_le G (rounded_unit G b loopless (Grid.input book x)))
    simpa using hh
  have hm : 0 ≤ a.mass :=
    Finset.sum_nonneg fun e _ => mul_nonneg (mul_nonneg (by norm_num)
      (Refined.weight_nonneg G e)) (by norm_num)
  rw [split_run,show value G (bellState a) = _ from bell_expectation G a loopless ha]
  change 745/1000 * value G ψ ≤ (1-Dyadic.prob)*(∫ x, f x ∂Grid.seeds V) +
    Dyadic.prob*(1+2*a.mass) - 5/10^7
  change 745/1000 * value G ψ ≤ _ at hs
  unfold Refined.c at hs
  unfold Dyadic.prob
  linarith only [hs,hl,hu,hm]

end QuantumXY.Qubit

noncomputable section
namespace QuantumXY.Weights
open MeasureTheory Qubit
variable {V : Type*} [Fintype V] [DecidableEq V] (W : Weights V) {G : Graph V}

/-- The guarantee is uniform over the allowed numerical and combinatorial choices. -/
theorem finite_for (hμ : ∀ i, 0 < G.μ i) (loopless : ∀ i, G.q i i = 0)
    (scale : ∀ e : V × V, W.padded.total * Refined.weight G e = W.padded.w e.1 e.2)
    {v : V → EuclideanSpace ℝ V} (hv : G.Primal v (1/10^22))
    {book : Grid.Book V} (hc : Grid.Law book) (a b : Matching G)
    (ha : ∀ d : Matching G, d.mass ≤ a.mass)
    (hb : ∀ d : Matching G, d.profit (Matching.net G v) ≤ b.profit (Matching.net G v))
    (ψ : State V) (hψ : ‖ψ‖ = 1) :
    745/1000 * W.energy ψ ≤ meanRun G v a b book W.energy := by
  have ht := W.padded.total_nonneg
  have ho := mul_le_mul_of_nonneg_left (finite_bound G v a b book hμ loopless hv hc ha hb ψ hψ) ht
  have he : W.padded.total * meanRun G v a b book (value G) -
      2 * meanRun G v a b book W.energy ≤ 3 * W.padded.total / 10^8 := by
    let A := fun x w => value G (run G v a b book x w)
    let B := fun x w => W.energy (run G v a b book x w)
    have hw (x : V → Grid.Letter V) :
        W.padded.total * (∫ w, A x w ∂Dyadic.fair 24) -
        2 * (∫ w, B x w ∂Dyadic.fair 24) ≤ 3 * W.padded.total / 10^8 := by
      rw [← integral_const_mul,← integral_const_mul,
        ← integral_sub Integrable.of_finite Integrable.of_finite]
      have h := integral_mono (μ := Dyadic.fair 24)
        (f := fun w => W.padded.total * A x w - 2*B x w) Integrable.of_finite
        (integrable_const _) (fun w => (abs_le.mp (W.transfer scale
          (run_unit G v a b book loopless x w))).2)
      simpa only [integral_const,probReal_univ,one_smul] using h
    unfold meanRun
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_sub Integrable.of_finite Integrable.of_finite]
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (μ := Grid.seeds V) Integrable.of_finite (integrable_const _) hw
  linarith only [ho,he,ht,(abs_le.mp (W.transfer scale hψ)).1]

/-- A single table for a vertex type works for all weighted instances.
The output is a genuine normalized state for every realization of the bits.
The zero-total case is covered by `Weights.zero_output`. -/
theorem finite_guarantee (V : Type*) [Fintype V] [DecidableEq V] :
    ∃ book : Grid.Book V, Grid.Law book ∧
    ∀ W : Weights V, 0 < W.total →
    ∃ (G : Graph V) (m : V → V → ℤ) (a b : Matching G),
      let v := Chord.rows m
      Chord.Small m ∧
      (∀ i, 0 < G.μ i) ∧ (∀ i, G.q i i = 0) ∧
      (∀ e : V × V, W.padded.total * Refined.weight G e = W.padded.w e.1 e.2) ∧
      G.Primal v (1/10^22) ∧ (∀ d : Matching G, d.mass ≤ a.mass) ∧
      (∀ d : Matching G, d.profit (Matching.net G v) ≤ b.profit (Matching.net G v)) ∧
      (∀ x w, ‖run G v a b book x w‖ = 1 ∧ BlockProduct (run G v a b book x w)) ∧
      ∀ ψ : State V, ‖ψ‖ = 1 → 745/1000 * W.energy ψ ≤ meanRun G v a b book W.energy := by
  obtain ⟨book,hc⟩ := Grid.exists_book V
  refine ⟨book,hc,fun W h => ?_⟩
  obtain ⟨G,hμ,loopless,scale⟩ := W.prepare h
  obtain ⟨m,hs,hv⟩ := Chord.finite_primal G
  let v := Chord.rows m
  obtain ⟨a,ha⟩ := Matching.maximum G (fun _ _ => 1)
  obtain ⟨b,hb⟩ := Matching.maximum G (Matching.net G v)
  exact ⟨G,m,a,b,hs,hμ,loopless,scale,hv,ha,hb,
    fun x r => ⟨run_unit G v a b book loopless x r,run_product G v a b book loopless x r⟩,
    W.finite_for hμ loopless scale hv hc a b ha hb⟩

/-- On a zero-weight instance return the all-zero computational basis state. -/
theorem zero_output (h : W.total = 0) :
    let zero : State V := EuclideanSpace.single (fun _ => false) 1
    ‖zero‖ = 1 ∧ BlockProduct zero ∧ ∀ ψ : State V, 745/1000 * W.energy ψ ≤ W.energy zero := by
  dsimp only
  constructor
  · rw [EuclideanSpace.single,PiLp.norm_single,norm_one]
  refine ⟨zero_blocks,fun ψ => ?_⟩
  rw [W.zero_energy h,W.zero_energy h,mul_zero]

end QuantumXY.Weights

noncomputable section
namespace QuantumXY.Weights
open Qubit MeasureTheory

private lemma one_word {k : ℕ} (u : Dyadic.Word k) :
    (Dyadic.fair k).real {u} = (1:ℝ) / 2^k := by
  simpa only [Finset.coe_singleton,Finset.card_singleton,Nat.cast_one] using
    Dyadic.fair_mass (k := k) {u}

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma flatten (h : (V → Grid.Letter V) → Dyadic.Word 24 → ℝ) :
    (∫ x, ∫ w, h x w ∂Dyadic.fair 24 ∂Grid.seeds V) =
      (∑ x, ∑ w, h x w) / (2:ℝ)^(Fintype.card V * Grid.depth V + 24) := by
  have hw (x : V → Grid.Letter V) :
      (∫ w, h x w ∂Dyadic.fair 24) = (1/(2:ℝ)^24) * ∑ w, h x w := by
    rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
    simp only [one_word, smul_eq_mul]
  simp_rw [hw]
  rw [integral_fintype Integrable.of_finite]
  have hx (x : V → Grid.Letter V) :
      (Grid.seeds V).real {x} = (1/(2:ℝ)^(Grid.depth V))^(Fintype.card V) := by
    rw [Grid.seeds, Dyadic.atom]
    simp only [Grid.coin, one_word, Finset.prod_const, Finset.card_univ]
  simp only [hx, smul_eq_mul, ← Finset.mul_sum, div_pow, one_pow, ← pow_mul]
  rw [pow_add, Nat.mul_comm (Fintype.card V)]
  ring

end QuantumXY.Weights
end
end
end
end
end
end
end

open QuantumXY QuantumXY.Qubit QuantumXY.Weights
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (W : Weights V) :
    ∃ f : (V → Grid.Letter V) → Dyadic.Word 24 → State V,
      (∀ x w, ‖f x w‖ = 1 ∧ BlockProduct (f x w)) ∧
      ∀ ψ : State V, ‖ψ‖ = 1 →
        (745:ℝ)/1000 * W.energy ψ ≤
          (∑ x, ∑ w, W.energy (f x w)) / (2:ℝ)^(Fintype.card V * Grid.depth V + 24) := by
  rcases W.total_nonneg.eq_or_lt with hz | hp
  · have H := W.zero_output hz.symm
    refine ⟨fun _ _ => EuclideanSpace.single (fun _ => false) 1, fun _ _ => ⟨H.1,H.2.1⟩, ?_⟩
    intro ψ _
    simp [W.zero_energy hz.symm]
  obtain ⟨book, _, h⟩ := Weights.finite_guarantee V
  obtain ⟨G, m, a, b, _, _, _, _, _, _, _, hu, good⟩ := h W hp
  refine ⟨run G (Chord.rows m) a b book, hu, ?_⟩
  intro ψ hψ
  exact (good ψ hψ).trans_eq (flatten (fun x w => W.energy (run G (Chord.rows m) a b book x w)))
