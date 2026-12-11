-- Prove2me | solution 1 for GaussMixGated.ExactReal.sketch_small_ball
-- status  : ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-11T12:05:16.245186+00:00
-- url     : https://prove2.me/submissions/dfcb3829-b669-4647-a6b2-190b69ca6994

import Mathlib
import Definitions.hex_d2.hex_07.Def_GaussMixGated_ExactReal_Jet

/-!
# Small-ball bound for one sketch (16)

`P(‖W(x)‖² ≤ T) ≤ 3^q (T / J_F(x))^{1/4}` follows from Markov's inequality for `‖W‖^{-1/2}` and
the negative-moment bound `E ‖W(x)‖^{-1/2} ≤ 3^q J_F(x)^{-1/4}` (`negMoment_sketch`).

* The noise of one sketch is `q` independent blocks `(g_ℓ, γ_ℓ) ∼ N(0, I_n) ⊗ N(0, 1)`, and `W(x)`
  is a multilinear form in the blocks: `W_j = ∑_κ Φ_{κ j} ∏_ℓ ξ_ℓ(pat κ ℓ)`. The monomials
  `∏_{ℓ<h} g_ℓ(i_ℓ) ∏_{ℓ≥h} γ_ℓ` have pairwise distinct block patterns, and `∑ Φ² = J_F(x)`
  (`sketch_eq_form`, `pat_injective`, `coefS_sq_sum`).
* **Block induction** (`mform_negMoment`): conditioning on all blocks but the first writes the
  form as `A ξ` with `ξ` the first block. The matrix bound `E ‖A ξ‖^{-1/2} ≤ 3 ‖A‖_F^{-1/2}`
  follows from the scalar one by Jensen's inequality for `t ↦ t^{-1/4}` over the rows of `A`
  (`oneBlock_matrix`), and `‖A‖_F²` is the squared norm of a form in one block fewer.
* **Scalar bound** (`oneBlock_blk`): `∑_b a_b ξ_b ∼ N(0, ‖a‖²)` by rotation invariance of the
  standard Gaussian, and `E |G|^{-1/2} ≤ 2⁻¹ · 4 + 1 = 3` for `G ∼ N(0, 1)`: the density is at
  most `1/2`, `∫_{-1}^{1} |t|^{-1/2} dt = 4`, and the integrand is at most `1` off `[-1, 1]`.
* `J_F(x) > 0` for `F ≠ 0` of degree at most `q` (`jet_pos`): otherwise every derivative of order
  at most `q` vanishes at `x`, so each `F_j` vanishes on every line through `x`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GaussMixGated.ExactReal.SmallBallProof

open GaussMixGated.ExactReal

noncomputable section

instance isProbabilityMeasure_gaussVec (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

/-! ### Helpers: continuity of the sketch, multilinear expansion of derivatives -/

open scoped ContDiff in
/-- Polynomial evaluation is smooth. -/
lemma contDiff_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ∞ (fun z : Fin n → ℝ => MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin n → ℝ => a))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℝ ℝ i)

open scoped ContDiff in
/-- `D^h F_j(x)[y]` is jointly continuous in `(x, y)`. -/
lemma continuous_derivApply {n r : ℕ} (F : PolyMap n r) (h : ℕ) (j : Fin r) :
    Continuous (fun p : (Fin n → ℝ) × (Fin h → Fin n → ℝ) => derivApply F h p.1 j p.2) := by
  have hc : Continuous (iteratedFDeriv ℝ h (fun z : Fin n → ℝ => MvPolynomial.eval z (F j))) :=
    (contDiff_eval (F j)).continuous_iteratedFDeriv (by exact_mod_cast le_top)
  exact (hc.comp continuous_fst).eval continuous_snd

/-- The sketch (16) is jointly continuous in its noise and its input. -/
lemma continuous_sketch {n r : ℕ} (F : PolyMap n r) (q : ℕ) (v : ℝ) :
    Continuous (fun p : SketchNoise n q × (Fin n → ℝ) => sketch F q v p.1.1 p.1.2 p.2) := by
  refine continuous_pi fun j => ?_
  simp only [sketch]
  refine continuous_finsetSum _ fun h _ => ?_
  refine (continuous_const.mul ?_).mul ?_
  · exact (continuous_derivApply F h j).comp
      (continuous_snd.prodMk (continuous_pi fun l => (continuous_apply _).comp
        (continuous_fst.comp continuous_fst)))
  · exact continuous_finsetProd _ fun l _ => (continuous_apply l).comp
      (continuous_snd.comp continuous_fst)

lemma continuous_sqNorm {r : ℕ} : Continuous (fun y : Fin r → ℝ => sqNorm y) := by
  unfold sqNorm; fun_prop

lemma sqNorm_nonneg {r : ℕ} (y : Fin r → ℝ) : 0 ≤ sqNorm y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma prod_fin_eq_prod_dite {h q : ℕ} (hh : h ≤ q) (f : Fin h → ℝ) :
    ∏ l : Fin h, f l = ∏ l : Fin q, (if hl : (l : ℕ) < h then f ⟨l, hl⟩ else 1) := by
  let f' : ℕ → ℝ := fun m => if hm : m < h then f ⟨m, hm⟩ else 1
  have h1 : ∏ l : Fin h, f l = ∏ l : Fin h, f' l :=
    Finset.prod_congr rfl fun l _ => by simp [f', l.isLt]
  have h2 : ∏ l : Fin q, (if hl : (l : ℕ) < h then f ⟨l, hl⟩ else 1) = ∏ l : Fin q, f' l := rfl
  rw [h1, h2, Fin.prod_univ_eq_prod_range f' h, Fin.prod_univ_eq_prod_range f' q]
  refine Finset.prod_subset (Finset.range_mono hh) fun m _ hmh => ?_
  have : ¬ m < h := fun hlt => hmh (Finset.mem_range.2 hlt)
  simp [f', this]

/-- Multilinear expansion of `D^h F_j(x)[y]` in the standard basis. -/
lemma derivApply_expand {n r : ℕ} (F : PolyMap n r) (h : ℕ) (x : Fin n → ℝ) (j : Fin r)
    (y : Fin h → Fin n → ℝ) :
    derivApply F h x j y =
      ∑ i : Fin h → Fin n, (∏ l, y l (i l)) * derivApply F h x j (fun l => Pi.single (i l) 1) := by
  unfold derivApply
  set M := iteratedFDeriv ℝ h (fun z => MvPolynomial.eval z (F j)) x
  have hy : y = fun l => ∑ k, y l k • (Pi.single k (1 : ℝ) : Fin n → ℝ) := by
    funext l m
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  rw [M.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [M.map_smul_univ, smul_eq_mul]

lemma jet_nonneg {n r : ℕ} (F : PolyMap n r) (q : ℕ) {v : ℝ} (hv : 0 ≤ v) (x : Fin n → ℝ) :
    0 ≤ jet F q v x := by
  unfold jet frobSq
  refine Finset.sum_nonneg fun h _ =>
    mul_nonneg (div_nonneg (pow_nonneg hv h) (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _

/-! ### `s ↦ s^{-1/4}` on `[0, ∞)`, as an extended real with `0 ↦ ∞` -/

/-- `nq s = s^{-1/4}` in `ℝ≥0∞` (so `nq 0 = ∞`). -/
def nq (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal s ^ (-(1 / 4 : ℝ))

lemma measurable_nq : Measurable nq := by
  show Measurable fun s : ℝ => ENNReal.ofReal s ^ (-(1 / 4 : ℝ))
  fun_prop

lemma nq_zero : nq 0 = ⊤ := by
  rw [nq, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by norm_num)]

lemma nq_of_pos {s : ℝ} (hs : 0 < s) : nq s = ENNReal.ofReal (s ^ (-(1 / 4 : ℝ))) :=
  ENNReal.ofReal_rpow_of_pos hs

lemma nq_one : nq 1 = 1 := by simp [nq]

lemma nq_mul {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : nq (s * t) = nq s * nq t := by
  unfold nq
  rw [ENNReal.ofReal_mul hs,
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]

/-! ### Jensen's inequality for `t ↦ t^{-1/4}` -/

/-- Weighted Jensen for the convex function `t ↦ t^{-1/4}` on `(0, ∞)`, via the power-mean
inequality for the exponent `-4`. -/
lemma jensen_quarter {ι : Type*} (s : Finset ι) (w y : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (hy : ∀ i ∈ s, 0 < y i) :
    (∑ i ∈ s, w i * y i) ^ (-(1 / 4 : ℝ)) ≤ ∑ i ∈ s, w i * y i ^ (-(1 / 4 : ℝ)) := by
  have hu : ∀ i ∈ s, 0 < y i ^ (-(1 / 4 : ℝ)) := fun i hi => Real.rpow_pos_of_pos (hy i hi) _
  have hyu : ∀ i ∈ s, y i = (y i ^ (-(1 / 4 : ℝ))) ^ (-4 : ℤ) := by
    intro i hi
    rw [← Real.rpow_intCast, ← Real.rpow_mul (hy i hi).le]
    norm_num
  obtain ⟨i₀, hi₀, hw₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hw1]; exact one_ne_zero : ∑ i ∈ s, w i ≠ 0)
  have hM : 0 < ∑ i ∈ s, w i * y i ^ (-(1 / 4 : ℝ)) :=
    Finset.sum_pos' (fun i hi => mul_nonneg (hw i hi) (hu i hi).le)
      ⟨i₀, hi₀, mul_pos (lt_of_le_of_ne (hw i₀ hi₀) (Ne.symm hw₀)) (hu i₀ hi₀)⟩
  have hJ := Real.zpow_arith_mean_le_arith_mean_zpow s w (fun i => y i ^ (-(1 / 4 : ℝ))) hw hw1
    hu (-4)
  have hsum : ∑ i ∈ s, w i * y i = ∑ i ∈ s, w i * (y i ^ (-(1 / 4 : ℝ))) ^ (-4 : ℤ) :=
    Finset.sum_congr rfl fun i hi => by rw [← hyu i hi]
  rw [hsum]
  calc (∑ i ∈ s, w i * (y i ^ (-(1 / 4 : ℝ))) ^ (-4 : ℤ)) ^ (-(1 / 4 : ℝ))
      ≤ ((∑ i ∈ s, w i * y i ^ (-(1 / 4 : ℝ))) ^ (-4 : ℤ)) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (zpow_pos hM _) hJ (by norm_num)
    _ = ∑ i ∈ s, w i * y i ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_intCast, ← Real.rpow_mul hM.le]
        norm_num

/-- Jensen in `ℝ≥0∞` form: for probability weights `w` and `y ≥ 0`,
`(∑ w y)^{-1/4} ≤ ∑ w y^{-1/4}`, where `0^{-1/4} = ∞`. -/
lemma nq_jensen {J : Type*} [Fintype J] (w y : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hw1 : ∑ j, w j = 1) (hy : ∀ j, 0 ≤ y j) :
    nq (∑ j, w j * y j) ≤ ∑ j, ENNReal.ofReal (w j) * nq (y j) := by
  classical
  by_cases hz : ∃ j, 0 < w j ∧ y j = 0
  · obtain ⟨j, hwj, hyj⟩ := hz
    have htop : ENNReal.ofReal (w j) * nq (y j) = ⊤ := by
      rw [hyj, nq_zero, ENNReal.mul_top (ENNReal.ofReal_pos.2 hwj).ne']
    have h1 : ENNReal.ofReal (w j) * nq (y j) ≤ ∑ i, ENNReal.ofReal (w i) * nq (y i) :=
      Finset.single_le_sum (f := fun i => ENNReal.ofReal (w i) * nq (y i))
        (fun i _ => zero_le) (Finset.mem_univ j)
    rw [htop, top_le_iff] at h1
    rw [h1]
    exact le_top
  simp only [not_exists, not_and] at hz
  have hwP : ∑ j ∈ Finset.univ.filter (fun j => 0 < w j), w j = 1 := by
    rw [Finset.sum_filter_of_ne (fun j _ hj => lt_of_le_of_ne (hw j) (Ne.symm hj)), hw1]
  have hyP : ∀ j ∈ Finset.univ.filter (fun j => 0 < w j), 0 < y j := fun j hj =>
    lt_of_le_of_ne (hy j) (Ne.symm (hz j (Finset.mem_filter.1 hj).2))
  have hsumP : ∑ j, w j * y j = ∑ j ∈ Finset.univ.filter (fun j => 0 < w j), w j * y j := by
    rw [Finset.sum_filter_of_ne]
    intro j _ hj
    exact lt_of_le_of_ne (hw j) (Ne.symm (left_ne_zero_of_mul hj))
  have hpos : 0 < ∑ j ∈ Finset.univ.filter (fun j => 0 < w j), w j * y j := by
    obtain ⟨j, hj, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [hwP]; exact one_ne_zero :
        ∑ j ∈ Finset.univ.filter (fun j => 0 < w j), w j ≠ 0)
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (hy i))
      ⟨j, hj, mul_pos (Finset.mem_filter.1 hj).2 (hyP j hj)⟩
  rw [hsumP, nq_of_pos hpos]
  calc ENNReal.ofReal ((∑ j ∈ Finset.univ.filter (fun j => 0 < w j), w j * y j) ^ (-(1 / 4 : ℝ)))
      ≤ ENNReal.ofReal (∑ j ∈ Finset.univ.filter (fun j => 0 < w j),
          w j * y j ^ (-(1 / 4 : ℝ))) :=
        ENNReal.ofReal_le_ofReal (jensen_quarter _ w y (fun j _ => hw j) hwP hyP)
    _ = ∑ j ∈ Finset.univ.filter (fun j => 0 < w j), ENNReal.ofReal (w j) * nq (y j) := by
        rw [ENNReal.ofReal_sum_of_nonneg
          (fun j _ => mul_nonneg (hw j) (Real.rpow_nonneg (hy j) _))]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [ENNReal.ofReal_mul (hw j), nq_of_pos (hyP j hj)]
    _ ≤ ∑ j, ENNReal.ofReal (w j) * nq (y j) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-! ### Negative moments of multilinear forms in independent blocks

A block `e ∈ E` has law `ν` and coordinates `φ_b(e)`, `b ∈ B`. The hypothesis `OneBlock ν φ`
is the scalar one-block bound `E |∑_b a_b φ_b|^{-1/2} ≤ 3 ‖a‖^{-1/2}`. -/

section Generic

variable {E B : Type} [MeasurableSpace E] [Fintype B]

/-- The vector-valued multilinear form `∑_β Φ β j ∏_ℓ φ_{β ℓ}(e ℓ)` in `k` blocks. -/
def mform (φ : B → E → ℝ) (k : ℕ) {J : Type} (Φ : (Fin k → B) → J → ℝ) (e : Fin k → E)
    (j : J) : ℝ :=
  ∑ β : Fin k → B, Φ β j * ∏ ℓ, φ (β ℓ) (e ℓ)

/-- The squared Frobenius norm of a coefficient tensor. -/
def tsq {k : ℕ} {J : Type} [Fintype J] (Φ : (Fin k → B) → J → ℝ) : ℝ :=
  ∑ β, ∑ j, Φ β j ^ 2

/-- The scalar one-block bound. -/
def OneBlock (ν : Measure E) (φ : B → E → ℝ) : Prop :=
  ∀ a : B → ℝ, ∫⁻ e, nq ((∑ b, a b * φ b e) ^ 2) ∂ν ≤ 3 * nq (∑ b, a b ^ 2)

/-- Push a tensor indexed by `K` forward along a pattern map `pat : K → (Fin k → B)`. -/
def pushT [DecidableEq B] {k : ℕ} {K J : Type} [Fintype K] (pat : K → Fin k → B)
    (Φ : K → J → ℝ) : (Fin k → B) → J → ℝ :=
  fun β j => ∑ κ ∈ Finset.univ.filter (fun κ => pat κ = β), Φ κ j

variable (ν : Measure E) [IsProbabilityMeasure ν] (φ : B → E → ℝ)

lemma measurable_lin (hφ : ∀ b, Measurable (φ b)) (a : B → ℝ) :
    Measurable fun e => (∑ b, a b * φ b e) ^ 2 :=
  (Finset.measurable_sum _ fun b _ => (hφ b).const_mul (a b)).pow_const 2

lemma measurable_mform (hφ : ∀ b, Measurable (φ b)) (k : ℕ) {J : Type}
    (Φ : (Fin k → B) → J → ℝ) (j : J) : Measurable fun e : Fin k → E => mform φ k Φ e j := by
  unfold mform
  exact Finset.measurable_sum _ fun β _ => (Finset.measurable_prod _ fun ℓ _ =>
    (hφ (β ℓ)).comp (measurable_pi_apply ℓ)).const_mul _

lemma measurable_formSq (hφ : ∀ b, Measurable (φ b)) (k : ℕ) {J : Type} [Fintype J]
    (Φ : (Fin k → B) → J → ℝ) :
    Measurable fun e : Fin k → E => nq (∑ j, mform φ k Φ e j ^ 2) :=
  measurable_nq.comp (Finset.measurable_sum _ fun j _ => (measurable_mform φ hφ k Φ j).pow_const 2)

omit [IsProbabilityMeasure ν] in
/-- The matrix one-block bound `E ‖A ξ‖^{-1/2} ≤ 3 ‖A‖_F^{-1/2}`, from the scalar one by
Jensen's inequality over the rows of `A`. -/
lemma oneBlock_matrix (hφ : ∀ b, Measurable (φ b)) (hA : OneBlock ν φ) {J : Type} [Fintype J]
    (a : J → B → ℝ) :
    ∫⁻ e, nq (∑ j, (∑ b, a j b * φ b e) ^ 2) ∂ν ≤ 3 * nq (∑ j, ∑ b, a j b ^ 2) := by
  obtain ⟨s, hs⟩ : ∃ s : J → ℝ, ∀ j, s j = ∑ b, a j b ^ 2 := ⟨_, fun _ => rfl⟩
  have hs0 : ∀ j, 0 ≤ s j := fun j => by rw [hs]; exact Finset.sum_nonneg fun b _ => sq_nonneg _
  have hRHS : ∑ j, ∑ b, a j b ^ 2 = ∑ j, s j := Finset.sum_congr rfl fun j _ => (hs j).symm
  rw [hRHS]
  rcases (Finset.sum_nonneg fun j _ => hs0 j : 0 ≤ ∑ j, s j).eq_or_lt with hS | hS
  · rw [← hS, nq_zero, ENNReal.mul_top (by norm_num)]
    exact le_top
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑ j, s j := ⟨_, rfl⟩
  rw [← hSdef] at hS ⊢
  have hSsum : ∑ j, s j / S = 1 := by rw [← Finset.sum_div, ← hSdef, div_self hS.ne']
  have ha0 : ∀ j, s j = 0 → ∀ b, a j b = 0 := by
    intro j hj b
    rw [hs] at hj
    exact (pow_eq_zero_iff two_ne_zero).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (a j b)).1 hj b (Finset.mem_univ _))
  obtain ⟨c, hc⟩ : ∃ c : J → B → ℝ, ∀ j b, c j b = a j b / Real.sqrt (s j) :=
    ⟨fun j b => a j b / Real.sqrt (s j), fun _ _ => rfl⟩
  have hpt : ∀ e, ∑ j, (∑ b, a j b * φ b e) ^ 2 =
      S * ∑ j, s j / S * (∑ b, c j b * φ b e) ^ 2 := by
    intro e
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hsj : s j = 0
    · simp [ha0 j hsj, hsj]
    · have hsj' : 0 < s j := lt_of_le_of_ne (hs0 j) (Ne.symm hsj)
      have hc' : ∑ b, c j b * φ b e = (∑ b, a j b * φ b e) / Real.sqrt (s j) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hc]
        ring
      rw [hc', div_pow, Real.sq_sqrt hsj'.le]
      have e1 : S * (s j / S * ((∑ b, a j b * φ b e) ^ 2 / s j)) =
          S / S * (s j / s j) * (∑ b, a j b * φ b e) ^ 2 := by ring
      rw [e1, div_self hS.ne', div_self hsj, one_mul, one_mul]
  have hmeas : ∀ j, Measurable fun e => nq ((∑ b, c j b * φ b e) ^ 2) :=
    fun j => measurable_nq.comp (measurable_lin φ hφ (c j))
  have hmeas2 : ∀ j, Measurable fun e =>
      ENNReal.ofReal (s j / S) * nq ((∑ b, c j b * φ b e) ^ 2) :=
    fun j => (hmeas j).const_mul _
  have hmeas3 : Measurable fun e =>
      ∑ j, ENNReal.ofReal (s j / S) * nq ((∑ b, c j b * φ b e) ^ 2) :=
    Finset.measurable_sum _ fun j _ => hmeas2 j
  have hpt' : ∀ e, nq (∑ j, (∑ b, a j b * φ b e) ^ 2) ≤
      nq S * ∑ j, ENNReal.ofReal (s j / S) * nq ((∑ b, c j b * φ b e) ^ 2) := by
    intro e
    rw [hpt e, nq_mul hS.le]
    exact mul_le_mul_right (nq_jensen (fun j => s j / S) (fun j => (∑ b, c j b * φ b e) ^ 2)
      (fun j => div_nonneg (hs0 j) hS.le) hSsum (fun j => sq_nonneg _)) _
  have hterm : ∀ j, ENNReal.ofReal (s j / S) * ∫⁻ e, nq ((∑ b, c j b * φ b e) ^ 2) ∂ν ≤
      ENNReal.ofReal (s j / S) * 3 := by
    intro j
    by_cases hsj : s j = 0
    · simp [hsj]
    · have hsj' : 0 < s j := lt_of_le_of_ne (hs0 j) (Ne.symm hsj)
      have hc1 : ∑ b, c j b ^ 2 = 1 := by
        have hcb : ∀ b, c j b ^ 2 = a j b ^ 2 / s j := fun b => by
          rw [hc, div_pow, Real.sq_sqrt hsj'.le]
        simp_rw [hcb]
        rw [← Finset.sum_div, ← hs, div_self hsj]
      exact mul_le_mul_right ((hA (c j)).trans (le_of_eq (by rw [hc1, nq_one, mul_one]))) _
  calc ∫⁻ e, nq (∑ j, (∑ b, a j b * φ b e) ^ 2) ∂ν
      ≤ ∫⁻ e, nq S * ∑ j, ENNReal.ofReal (s j / S) * nq ((∑ b, c j b * φ b e) ^ 2) ∂ν :=
        lintegral_mono hpt'
    _ = nq S * ∑ j, ENNReal.ofReal (s j / S) * ∫⁻ e, nq ((∑ b, c j b * φ b e) ^ 2) ∂ν := by
        rw [lintegral_const_mul _ hmeas3, lintegral_finsetSum _ fun j _ => hmeas2 j]
        congr 1
        exact Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (hmeas j)
    _ ≤ nq S * ∑ j, ENNReal.ofReal (s j / S) * 3 :=
        mul_le_mul_right (Finset.sum_le_sum fun j _ => hterm j) _
    _ = 3 * nq S := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun j _ => div_nonneg (hs0 j) hS.le,
          hSsum, ENNReal.ofReal_one, one_mul, mul_comm]

omit [MeasurableSpace E] in
/-- Splitting off the first block of a form. -/
lemma mform_cons (k : ℕ) {J : Type} (Φ : (Fin (k + 1) → B) → J → ℝ) (y : E) (e : Fin k → E)
    (j : J) :
    mform φ (k + 1) Φ (Fin.cons y e) j =
      ∑ b, mform φ k (fun β' j => Φ (Fin.cons b β') j) e j * φ b y := by
  have hce : ∀ p : B × (Fin k → B), (Fin.consEquiv fun _ : Fin (k + 1) => B) p =
      Fin.cons p.1 p.2 := fun p => rfl
  unfold mform
  conv_lhs => rw [← (Fin.consEquiv fun _ : Fin (k + 1) => B).sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun β' _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [hce, Fin.cons_zero, Fin.cons_succ]
  ring

/-- **Block induction**: `E ‖W‖^{-1/2} ≤ 3^k ‖Φ‖_F^{-1/2}` for a form `W` in `k` independent
blocks. Conditioning on all blocks but the first turns `W` into `A ξ` for a matrix `A` whose
entries are forms in `k - 1` blocks, and `‖A‖_F²` is the squared norm of the form with values in
`J × B` obtained by splitting off the first index. -/
theorem mform_negMoment (hφ : ∀ b, Measurable (φ b)) (hA : OneBlock ν φ) (k : ℕ) :
    ∀ {J : Type} [Fintype J] (Φ : (Fin k → B) → J → ℝ),
      ∫⁻ e, nq (∑ j, mform φ k Φ e j ^ 2) ∂(Measure.pi fun _ : Fin k => ν) ≤
        3 ^ k * nq (tsq Φ) := by
  induction k with
  | zero =>
    intro J _ Φ
    have hc : ∀ e : Fin 0 → E, ∑ j, mform φ 0 Φ e j ^ 2 = tsq Φ := by
      intro e
      simp [mform, tsq]
    simp_rw [hc]
    rw [lintegral_const, measure_univ, mul_one, pow_zero, one_mul]
  | succ k ih =>
    intro J _ Φ
    set Φ' : (Fin k → B) → J × B → ℝ := fun β' p => Φ (Fin.cons p.2 β') p.1 with hΦ'
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => ν) 0
    have hsymm : ∀ p : E × (Fin k → E),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => E) 0).symm p =
          (Fin.cons p.1 p.2 : Fin (k + 1) → E) := by
      intro p
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
      rfl
    have hGm := measurable_formSq φ hφ (k + 1) Φ
    have hGc : Measurable fun p : E × (Fin k → E) =>
        nq (∑ j, mform φ (k + 1) Φ (Fin.cons p.1 p.2) j ^ 2) := by
      have h : (fun p : E × (Fin k → E) =>
          nq (∑ j, mform φ (k + 1) Φ (Fin.cons p.1 p.2) j ^ 2)) =
          (fun e => nq (∑ j, mform φ (k + 1) Φ e j ^ 2)) ∘
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => E) 0).symm := by
        funext p
        simp only [Function.comp_apply, hsymm]
      rw [h]
      exact hGm.comp (MeasurableEquiv.measurable _)
    have hinner : ∀ e' : Fin k → E,
        ∫⁻ y, nq (∑ j, mform φ (k + 1) Φ (Fin.cons y e') j ^ 2) ∂ν ≤
          3 * nq (∑ p, mform φ k Φ' e' p ^ 2) := by
      intro e'
      calc ∫⁻ y, nq (∑ j, mform φ (k + 1) Φ (Fin.cons y e') j ^ 2) ∂ν
          = ∫⁻ y, nq (∑ j, (∑ b, mform φ k (fun β' j => Φ (Fin.cons b β') j) e' j * φ b y) ^ 2)
              ∂ν := by
            refine lintegral_congr fun y => ?_
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mform_cons]
        _ ≤ 3 * nq (∑ j, ∑ b, mform φ k (fun β' j => Φ (Fin.cons b β') j) e' j ^ 2) :=
            oneBlock_matrix ν φ hφ hA _
        _ = 3 * nq (∑ p, mform φ k Φ' e' p ^ 2) := by
            rw [Fintype.sum_prod_type]
            rfl
    have htsq : tsq Φ' = tsq Φ := by
      unfold tsq
      conv_rhs => rw [← (Fin.consEquiv fun _ : Fin (k + 1) => B).sum_comp,
        Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun β' _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rfl
    calc ∫⁻ e, nq (∑ j, mform φ (k + 1) Φ e j ^ 2) ∂(Measure.pi fun _ : Fin (k + 1) => ν)
        = ∫⁻ p, nq (∑ j, mform φ (k + 1) Φ
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => E) 0).symm p) j ^ 2)
            ∂(ν.prod (Measure.pi fun _ : Fin k => ν)) := ((hmp.symm _).lintegral_comp hGm).symm
      _ = ∫⁻ p, nq (∑ j, mform φ (k + 1) Φ (Fin.cons p.1 p.2) j ^ 2)
            ∂(ν.prod (Measure.pi fun _ : Fin k => ν)) := by
          refine lintegral_congr fun p => ?_
          rw [hsymm]
      _ = ∫⁻ e', ∫⁻ y, nq (∑ j, mform φ (k + 1) Φ (Fin.cons y e') j ^ 2) ∂ν
            ∂(Measure.pi fun _ : Fin k => ν) := lintegral_prod_symm _ hGc.aemeasurable
      _ ≤ ∫⁻ e', 3 * nq (∑ p, mform φ k Φ' e' p ^ 2) ∂(Measure.pi fun _ : Fin k => ν) :=
          lintegral_mono hinner
      _ = 3 * ∫⁻ e', nq (∑ p, mform φ k Φ' e' p ^ 2) ∂(Measure.pi fun _ : Fin k => ν) :=
          lintegral_const_mul _ (measurable_formSq φ hφ k Φ')
      _ ≤ 3 * (3 ^ k * nq (tsq Φ')) := mul_le_mul_right (ih Φ') _
      _ = 3 ^ (k + 1) * nq (tsq Φ) := by rw [htsq, ← mul_assoc, pow_succ']

omit [MeasurableSpace E] in
lemma mform_pushT [DecidableEq B] {k : ℕ} {K J : Type} [Fintype K] (pat : K → Fin k → B)
    (Φ : K → J → ℝ) (e : Fin k → E) (j : J) :
    mform φ k (pushT pat Φ) e j = ∑ κ, Φ κ j * ∏ ℓ, φ (pat κ ℓ) (e ℓ) := by
  unfold mform pushT
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ pat (fun κ => Φ κ j * ∏ ℓ, φ (pat κ ℓ) (e ℓ))]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun κ hκ => ?_
  rw [(Finset.mem_filter.1 hκ).2]

end Generic

lemma tsq_pushT {B : Type} [Fintype B] [DecidableEq B] {k : ℕ} {K J : Type} [Fintype K]
    [Fintype J] (pat : K → Fin k → B) (hpat : Function.Injective pat) (Φ : K → J → ℝ) :
    tsq (pushT pat Φ) = ∑ κ, ∑ j, Φ κ j ^ 2 := by
  unfold tsq pushT
  have hfib : ∀ (β : Fin k → B) (j : J),
      (∑ κ ∈ Finset.univ.filter (fun κ => pat κ = β), Φ κ j) ^ 2 =
        ∑ κ ∈ Finset.univ.filter (fun κ => pat κ = β), Φ κ j ^ 2 := by
    intro β j
    rcases (Finset.univ.filter (fun κ => pat κ = β)).eq_empty_or_nonempty with h | ⟨κ₀, hκ₀⟩
    · simp [h]
    · have hs : Finset.univ.filter (fun κ => pat κ = β) = {κ₀} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨hκ₀, fun κ hκ => hpat ?_⟩
        rw [(Finset.mem_filter.1 hκ).2, (Finset.mem_filter.1 hκ₀).2]
      rw [hs, Finset.sum_singleton, Finset.sum_singleton]
  simp_rw [hfib]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_fiberwise Finset.univ pat (fun κ => Φ κ j ^ 2)

/-! ### The one-dimensional constant: `E |G|^{-1/2} ≤ 3` -/

lemma gaussianPDF_le_half (x : ℝ) : gaussianPDF 0 1 x ≤ 2⁻¹ := by
  have h2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [Real.pi_gt_three]
  have h1 : gaussianPDFReal 0 1 x ≤ 2⁻¹ := by
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := by
          gcongr
          exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
      _ ≤ 2⁻¹ := by rw [mul_one]; exact inv_anti₀ (by norm_num) h2
  calc gaussianPDF 0 1 x = ENNReal.ofReal (gaussianPDFReal 0 1 x) := rfl
    _ ≤ ENNReal.ofReal 2⁻¹ := ENNReal.ofReal_le_ofReal h1
    _ = 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos two_pos]; simp

lemma lintegral_Icc01 : ∫⁻ x in Set.Icc (0 : ℝ) 1, nq (x ^ 2) = 2 := by
  rw [← setLIntegral_congr Ioc_ae_eq_Icc]
  have hfx : Set.EqOn (fun x : ℝ => nq (x ^ 2)) (fun x => ENNReal.ofReal (x ^ (-(1 / 2 : ℝ))))
      (Set.Ioc 0 1) := by
    intro x hx
    show nq (x ^ 2) = ENNReal.ofReal (x ^ (-(1 / 2 : ℝ)))
    rw [nq_of_pos (pow_pos hx.1 2), ← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]
    norm_num
  rw [setLIntegral_congr_fun measurableSet_Ioc hfx]
  have hint : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have h12 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => Real.rpow_nonneg hx.1.le _),
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))), h12, Real.one_rpow,
    Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  norm_num

lemma lintegral_Icc_nq_sq : ∫⁻ x in Set.Icc (-1 : ℝ) 1, nq (x ^ 2) ≤ 4 := by
  have hm : Measurable fun x : ℝ => nq (x ^ 2) := measurable_nq.comp (measurable_id'.pow_const 2)
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ≥0∞, g = (Set.Icc (0 : ℝ) 1).indicator fun x => nq (x ^ 2) :=
    ⟨_, rfl⟩
  have hgm : Measurable g := by rw [hg]; exact hm.indicator measurableSet_Icc
  have hpt : ∀ x, (Set.Icc (-1 : ℝ) 1).indicator (fun x => nq (x ^ 2)) x ≤ g x + g (-x) := by
    intro x
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hx, hg]
      by_cases h0 : 0 ≤ x
      · rw [Set.indicator_of_mem (show x ∈ Set.Icc (0 : ℝ) 1 from ⟨h0, hx.2⟩)]
        exact le_self_add
      · rw [Set.indicator_of_mem (show -x ∈ Set.Icc (0 : ℝ) 1 from
          ⟨by linarith, by linarith [hx.1]⟩), neg_sq]
        exact le_add_self
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  have hneg : ∫⁻ x, g (-x) = ∫⁻ x, g x := lintegral_neg_eq_self g
  have hadd : ∫⁻ x, (g x + g (-x)) = (∫⁻ x, g x) + ∫⁻ x, g (-x) :=
    lintegral_add_left hgm (fun x => g (-x))
  have hg01 : ∫⁻ x, g x = ∫⁻ x in Set.Icc (0 : ℝ) 1, nq (x ^ 2) := by
    rw [hg, lintegral_indicator measurableSet_Icc]
  rw [← lintegral_indicator measurableSet_Icc]
  calc ∫⁻ x, (Set.Icc (-1 : ℝ) 1).indicator (fun x => nq (x ^ 2)) x
      ≤ ∫⁻ x, (g x + g (-x)) := lintegral_mono hpt
    _ = 2 * ∫⁻ x in Set.Icc (0 : ℝ) 1, nq (x ^ 2) := by rw [hadd, hneg, hg01, two_mul]
    _ = 4 := by rw [lintegral_Icc01]; norm_num

lemma lintegral_nq_sq_std : ∫⁻ t, nq (t ^ 2) ∂gaussianReal 0 1 ≤ 3 := by
  have hm : Measurable fun x : ℝ => nq (x ^ 2) := measurable_nq.comp (measurable_id'.pow_const 2)
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hm]
  have hpt : ∀ x, (gaussianPDF 0 1 * fun t => nq (t ^ 2)) x ≤
      (Set.Icc (-1 : ℝ) 1).indicator (fun t => 2⁻¹ * nq (t ^ 2)) x + gaussianPDF 0 1 x := by
    intro x
    simp only [Pi.mul_apply]
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      exact (mul_le_mul_left (gaussianPDF_le_half x) _).trans le_self_add
    · rw [Set.indicator_of_notMem hx, zero_add]
      have h1 : 1 ≤ x ^ 2 := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hx
        rcases hx with h | h <;> nlinarith
      have h2 : nq (x ^ 2) ≤ 1 := ENNReal.rpow_le_one_of_one_le_of_neg
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1) (by norm_num)
      calc gaussianPDF 0 1 x * nq (x ^ 2) ≤ gaussianPDF 0 1 x * 1 := mul_le_mul_right h2 _
        _ = gaussianPDF 0 1 x := mul_one _
  have h4 : (2 : ℝ≥0∞)⁻¹ * 4 + 1 = 3 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    norm_num
  calc ∫⁻ x, (gaussianPDF 0 1 * fun t => nq (t ^ 2)) x
      ≤ ∫⁻ x, ((Set.Icc (-1 : ℝ) 1).indicator (fun t => 2⁻¹ * nq (t ^ 2)) x +
          gaussianPDF 0 1 x) := lintegral_mono hpt
    _ = 2⁻¹ * (∫⁻ x in Set.Icc (-1 : ℝ) 1, nq (x ^ 2)) + 1 := by
        rw [lintegral_add_right _ (measurable_gaussianPDF 0 1),
          lintegral_indicator measurableSet_Icc, lintegral_const_mul _ hm,
          lintegral_gaussianPDF_eq_one 0 one_ne_zero]
    _ ≤ 2⁻¹ * 4 + 1 := add_le_add (mul_le_mul_right lintegral_Icc_nq_sq _) le_rfl
    _ = 3 := h4

lemma lintegral_nq_sq_gauss {σ2 : ℝ} (hσ : 0 ≤ σ2) :
    ∫⁻ t, nq (t ^ 2) ∂gaussianReal 0 σ2.toNNReal ≤ 3 * nq σ2 := by
  rcases hσ.eq_or_lt with h | h
  · rw [← h, nq_zero, ENNReal.mul_top (by norm_num)]
    exact le_top
  have hm : Measurable fun x : ℝ => nq (x ^ 2) := measurable_nq.comp (measurable_id'.pow_const 2)
  have hmap : gaussianReal 0 σ2.toNNReal =
      (gaussianReal 0 1).map (fun z => Real.sqrt σ2 * z) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    rw [Real.coe_toNNReal _ hσ]
    simp [Real.sq_sqrt hσ]
  rw [hmap, lintegral_map hm (measurable_id'.const_mul _)]
  have hfac : ∀ z : ℝ, nq ((Real.sqrt σ2 * z) ^ 2) = nq σ2 * nq (z ^ 2) := by
    intro z
    rw [mul_pow, Real.sq_sqrt hσ, nq_mul hσ]
  simp_rw [hfac]
  rw [lintegral_const_mul _ hm, mul_comm (nq σ2)]
  exact mul_le_mul_left lintegral_nq_sq_std _

/-- The law of `∑ a_i y_i` under `N(0, I)` on `ι → ℝ` is `N(0, ∑ a_i²)` (rotation invariance of
the standard Gaussian). -/
lemma lintegral_lin_pi {ι : Type} [Fintype ι] (a : ι → ℝ) {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ y, H (∑ i, a i * y i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      ∫⁻ t, H t ∂gaussianReal 0 (∑ i, a i ^ 2).toNNReal := by
  set L : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ (WithLp.toLp 2 a) with hL
  have hLy : ∀ y : ι → ℝ, L (WithLp.toLp 2 y) = ∑ i, a i * y i := by
    intro y
    simp [hL, PiLp.inner_apply, mul_comm]
  have hLm : Measurable L := L.continuous.measurable
  calc ∫⁻ y, H (∑ i, a i * y i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = ∫⁻ y, (H ∘ L) (WithLp.toLp 2 y) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
        refine lintegral_congr fun y => ?_
        rw [Function.comp_apply, hLy]
    _ = ∫⁻ z, (H ∘ L) z ∂((Measure.pi fun _ : ι => gaussianReal 0 1).map (WithLp.toLp 2)) :=
        (lintegral_map (hH.comp hLm) (WithLp.measurable_toLp 2 _)).symm
    _ = ∫⁻ z, (H ∘ L) z ∂(stdGaussian (EuclideanSpace ℝ ι)) := by rw [map_pi_eq_stdGaussian]
    _ = ∫⁻ t, H t ∂((stdGaussian (EuclideanSpace ℝ ι)).map L) := (lintegral_map hH hLm).symm
    _ = ∫⁻ t, H t ∂gaussianReal 0 (∑ i, a i ^ 2).toNNReal := by
        rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
          variance_dual_stdGaussian, hL, innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq]

/-! ### One block of the sketch noise: `(g_ℓ, γ_ℓ) ∼ N(0, I_n) ⊗ N(0, 1)` -/

/-- One block `(g_ℓ, γ_ℓ)` of the sketch noise. -/
abbrev Blk (n : ℕ) := (Fin n → ℝ) × ℝ

/-- The law of one block. -/
def blk (n : ℕ) : Measure (Blk n) := (gaussVec n).prod (gaussianReal 0 1)

instance (n : ℕ) : IsProbabilityMeasure (blk n) := by unfold blk; infer_instance

/-- Coordinates of a block: `crd (castSucc i) = g_i` and `crd (last n) = γ`. -/
def crd (n : ℕ) (b : Fin (n + 1)) (e : Blk n) : ℝ :=
  (Fin.snoc (α := fun _ => ℝ) e.1 e.2 : Fin (n + 1) → ℝ) b

@[simp] lemma crd_castSucc (n : ℕ) (i : Fin n) (e : Blk n) : crd n i.castSucc e = e.1 i := by
  simp [crd]

@[simp] lemma crd_last (n : ℕ) (e : Blk n) : crd n (Fin.last n) e = e.2 := by simp [crd]

lemma measurable_crd (n : ℕ) (b : Fin (n + 1)) : Measurable (crd n b) := by
  induction b using Fin.lastCases with
  | last =>
    have h : crd n (Fin.last n) = Prod.snd := funext (crd_last n)
    rw [h]
    exact measurable_snd
  | cast i =>
    have h : crd n i.castSucc = fun e => e.1 i := funext (crd_castSucc n i)
    rw [h]
    exact (measurable_pi_apply i).comp measurable_fst

/-- The `n + 1` coordinates of a block are independent standard Gaussians. -/
lemma lintegral_blk (n : ℕ) {H : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ e, H (fun b => crd n b e) ∂blk n =
      ∫⁻ y, H y ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) := by
  have hmp := (Measure.measurePreserving_swap).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) (Fin.last n))
  have hf : Measurable fun e : Blk n => H (fun b => crd n b e) :=
    hH.comp (measurable_pi_lambda _ fun b => measurable_crd n b)
  calc ∫⁻ e, H (fun b => crd n b e) ∂blk n
      = ∫⁻ y, H (fun b => crd n b (Prod.swap
          (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n) y)))
          ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) := (hmp.lintegral_comp hf).symm
    _ = ∫⁻ y, H y ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) := by
        refine lintegral_congr fun y => ?_
        congr 1
        funext b
        have hsw : Prod.swap (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n) y) =
            (Fin.init y, y (Fin.last n)) := by
          rw [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_last]
          rfl
        rw [hsw]
        show (Fin.snoc (α := fun _ => ℝ) (Fin.init y) (y (Fin.last n)) : Fin (n + 1) → ℝ) b = y b
        rw [Fin.snoc_init_self]

/-- The one-block bound for the sketch noise. -/
lemma oneBlock_blk (n : ℕ) : OneBlock (blk n) (crd n) := by
  intro a
  have hco : ∀ b, Measurable fun y : Fin (n + 1) → ℝ => y b := fun b => measurable_pi_apply b
  have hH : Measurable fun y : Fin (n + 1) → ℝ => nq ((∑ b, a b * y b) ^ 2) :=
    measurable_nq.comp ((Finset.measurable_sum _ fun b _ => (hco b).const_mul (a b)).pow_const 2)
  have hG : Measurable fun t : ℝ => nq (t ^ 2) := measurable_nq.comp (measurable_id'.pow_const 2)
  refine (lintegral_blk n hH).trans_le ?_
  refine (lintegral_lin_pi a hG).trans_le ?_
  exact lintegral_nq_sq_gauss (Finset.sum_nonneg fun b _ => sq_nonneg (a b))

/-! ### The sketch as a multilinear form in the blocks -/

/-- Monomial labels: a derivative order `h ≤ q` and a multi-index `i ∈ [n]^h`. -/
abbrev SIdx (n q : ℕ) := Σ h : Fin (q + 1), (Fin (h : ℕ) → Fin n)

/-- The block pattern of `∏_{ℓ<h} g_ℓ(i_ℓ) ∏_{ℓ≥h} γ_ℓ`. -/
def pat (n q : ℕ) (κ : SIdx n q) (ℓ : Fin q) : Fin (n + 1) :=
  if hl : (ℓ : ℕ) < (κ.1 : ℕ) then (κ.2 ⟨ℓ, hl⟩).castSucc else Fin.last n

/-- The coefficient `(v^{h/2}/√h!) D^h F_j(x)[e_{i_1}, …, e_{i_h}]`. -/
def coefS {n r : ℕ} (F : PolyMap n r) (q : ℕ) (v : ℝ) (x : Fin n → ℝ)
    (κ : SIdx n q) (j : Fin r) : ℝ :=
  Real.sqrt v ^ (κ.1 : ℕ) / Real.sqrt ((κ.1 : ℕ).factorial : ℝ) *
    derivApply F κ.1 x j (fun l => Pi.single (κ.2 l) 1)

lemma pat_injective (n q : ℕ) : Function.Injective (pat n q) := by
  rintro ⟨h, i⟩ ⟨h', i'⟩ hp
  have hh : h = h' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hlt
    · have hq : (h : ℕ) < q := lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp h'.isLt)
      have e1 : pat n q ⟨h, i⟩ ⟨h, hq⟩ = Fin.last n := by simp [pat]
      have e2 : pat n q ⟨h', i'⟩ ⟨h, hq⟩ = (i' ⟨h, hlt⟩).castSucc := by simp [pat, hlt]
      have := congrFun hp ⟨h, hq⟩
      rw [e1, e2] at this
      exact Fin.castSucc_ne_last _ this.symm
    · have hq : (h' : ℕ) < q := lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp h.isLt)
      have e1 : pat n q ⟨h', i'⟩ ⟨h', hq⟩ = Fin.last n := by simp [pat]
      have e2 : pat n q ⟨h, i⟩ ⟨h', hq⟩ = (i ⟨h', hlt⟩).castSucc := by simp [pat, hlt]
      have := congrFun hp ⟨h', hq⟩
      rw [e1, e2] at this
      exact Fin.castSucc_ne_last _ this
  subst hh
  have hi : i = i' := by
    funext l
    have hq : (l : ℕ) < q := lt_of_lt_of_le l.isLt (Nat.lt_succ_iff.mp h.isLt)
    have e : ∀ i : Fin (h : ℕ) → Fin n, pat n q ⟨h, i⟩ ⟨l, hq⟩ = (i l).castSucc := by
      intro i
      simp [pat, l.isLt]
    have := congrFun hp ⟨l, hq⟩
    rw [e, e] at this
    exact Fin.castSucc_injective _ this
  rw [hi]

lemma mono_eq {n q : ℕ} (h : Fin (q + 1)) (i : Fin (h : ℕ) → Fin n) (e : Fin q → Blk n) :
    (∏ l : Fin (h : ℕ), (e (Fin.castLE (Nat.lt_succ_iff.mp h.isLt) l)).1 (i l)) *
        ∏ l ∈ Finset.univ.filter (fun l : Fin q => (h : ℕ) ≤ (l : ℕ)), (e l).2 =
      ∏ ℓ, crd n (pat n q ⟨h, i⟩ ℓ) (e ℓ) := by
  rw [prod_fin_eq_prod_dite (Nat.lt_succ_iff.mp h.isLt), Finset.prod_filter,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  by_cases hl : (ℓ : ℕ) < h
  · have hc : Fin.castLE (Nat.lt_succ_iff.mp h.isLt) ⟨ℓ, hl⟩ = ℓ := Fin.ext rfl
    have hnot : ¬ (h : ℕ) ≤ ℓ := not_le.2 hl
    simp [pat, hl, hc, hnot]
  · have hle : (h : ℕ) ≤ ℓ := not_lt.1 hl
    simp [pat, hl, hle]

lemma sketch_eq_form {n r : ℕ} (F : PolyMap n r) (q : ℕ) (v : ℝ) (x : Fin n → ℝ)
    (e : Fin q → Blk n) (j : Fin r) :
    sketch F q v (fun ℓ => (e ℓ).1) (fun ℓ => (e ℓ).2) x j =
      ∑ κ : SIdx n q, coefS F q v x κ j * ∏ ℓ, crd n (pat n q κ ℓ) (e ℓ) := by
  rw [Fintype.sum_sigma]
  simp only [sketch]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [derivApply_expand, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mono_eq h i e]
  simp only [coefS]
  ring

lemma coefS_sq_sum {n r : ℕ} (F : PolyMap n r) (q : ℕ) {v : ℝ} (hv : 0 < v) (x : Fin n → ℝ) :
    ∑ κ : SIdx n q, ∑ j, coefS F q v x κ j ^ 2 = jet F q v x := by
  rw [Fintype.sum_sigma, jet,
    ← Fin.sum_univ_eq_sum_range (fun m => v ^ m / (m.factorial : ℝ) * frobSq F m x) (q + 1)]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hc : (Real.sqrt v ^ (h : ℕ) / Real.sqrt ((h : ℕ).factorial : ℝ)) ^ 2 =
      v ^ (h : ℕ) / ((h : ℕ).factorial : ℝ) := by
    rw [div_pow, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hv.le,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [coefS, mul_pow, hc, frobSq]
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

lemma sqNorm_sketch_eq {n r : ℕ} (F : PolyMap n r) (q : ℕ) (v : ℝ) (x : Fin n → ℝ)
    (e : Fin q → Blk n) :
    sqNorm (sketch F q v (fun ℓ => (e ℓ).1) (fun ℓ => (e ℓ).2) x) =
      ∑ j, mform (crd n) q (pushT (pat n q) (coefS F q v x)) e j ^ 2 := by
  unfold sqNorm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mform_pushT, sketch_eq_form]

/-- `E ‖W(x)‖^{-1/2} ≤ 3^q J_F(x)^{-1/4}` for one sketch. -/
theorem negMoment_sketch {n r : ℕ} (F : PolyMap n r) (q : ℕ) {v : ℝ} (hv : 0 < v)
    (x : Fin n → ℝ) :
    ∫⁻ ρ, nq (sqNorm (sketch F q v ρ.1 ρ.2 x)) ∂sketchNoise n q ≤ 3 ^ q * nq (jet F q v x) := by
  have hmp := measurePreserving_arrowProdEquivProdArrow (Fin n → ℝ) ℝ (Fin q)
    (fun _ => gaussVec n) (fun _ => gaussianReal 0 1)
  have hW : Measurable fun ρ : SketchNoise n q => nq (sqNorm (sketch F q v ρ.1 ρ.2 x)) :=
    measurable_nq.comp (continuous_sqNorm.comp ((continuous_sketch F q v).comp
      (continuous_id.prodMk continuous_const))).measurable
  calc ∫⁻ ρ, nq (sqNorm (sketch F q v ρ.1 ρ.2 x)) ∂sketchNoise n q
      = ∫⁻ e, nq (sqNorm (sketch F q v (fun ℓ => (e ℓ).1) (fun ℓ => (e ℓ).2) x))
          ∂(Measure.pi fun _ : Fin q => blk n) := (hmp.lintegral_comp hW).symm
    _ = ∫⁻ e, nq (∑ j, mform (crd n) q (pushT (pat n q) (coefS F q v x)) e j ^ 2)
          ∂(Measure.pi fun _ : Fin q => blk n) := by
        refine lintegral_congr fun e => ?_
        rw [sqNorm_sketch_eq]
    _ ≤ 3 ^ q * nq (tsq (pushT (pat n q) (coefS F q v x))) :=
        mform_negMoment (blk n) (crd n) (measurable_crd n) (oneBlock_blk n) q _
    _ = 3 ^ q * nq (jet F q v x) := by
        rw [tsq_pushT _ (pat_injective n q), coefS_sq_sum F q hv x]

/-! ### `J_F(x) > 0` for a nonzero `F` of degree at most `q`

If `J_F(x) = 0`, every `D^h F_j(x)` with `h ≤ q` vanishes. On the line `t ↦ x + t y`, `F_j` is a
univariate polynomial of degree at most `q` whose derivatives of order at most `q` vanish at `0`,
so it is zero; hence `F_j = 0`. -/

lemma eval_line {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x y : Fin n → ℝ) (t : ℝ) :
    Polynomial.eval t (MvPolynomial.aeval
        (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) p) =
      MvPolynomial.eval (x + t • y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, map_mul, MvPolynomial.eval_X]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma natDegree_line_le {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x y : Fin n → ℝ) :
    (MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X)
      p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff p]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Finsupp.prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have h1 : ∀ i, (Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X).natDegree ≤ 1 :=
    fun i => by compute_degree
  refine le_trans (Finset.sum_le_sum fun i _ =>
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left (s i) (h1 i))) ?_
  simp only [mul_one]
  exact MvPolynomial.le_totalDegree hs

lemma iteratedDeriv_eval_poly (P : Polynomial ℝ) (k : ℕ) :
    iteratedDeriv k (fun t => P.eval t) = fun t => (Polynomial.derivative^[k] P).eval t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [Polynomial.deriv, Function.iterate_succ_apply']

open scoped ContDiff in
lemma iteratedDeriv_line {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (x y : Fin n → ℝ) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => f (x + t • y)) 0 = iteratedFDeriv ℝ k f x (fun _ => y) := by
  set L : ℝ →L[ℝ] (Fin n → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight y with hL
  have hcomp : (fun t : ℝ => f (x + t • y)) = (fun z => f (x + z)) ∘ L := by
    funext t
    simp [hL]
  have hf' : ContDiff ℝ ∞ (fun z => f (x + z)) := hf.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, hcomp,
    L.iteratedFDeriv_comp_right hf' 0 (by exact_mod_cast le_top),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  simp [hL]

lemma derivApply_eq_zero {n r : ℕ} {F : PolyMap n r} {q : ℕ} {v : ℝ} (hv : 0 < v)
    {x : Fin n → ℝ} (hJ : jet F q v x = 0) {h : ℕ} (hh : h ≤ q) (j : Fin r)
    (y : Fin h → Fin n → ℝ) : derivApply F h x j y = 0 := by
  have hnn : ∀ m ∈ Finset.range (q + 1), 0 ≤ v ^ m / (m.factorial : ℝ) * frobSq F m x :=
    fun m _ => mul_nonneg (div_nonneg (pow_nonneg hv.le m) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
  unfold jet at hJ
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hJ h
    (Finset.mem_range.2 (Nat.lt_succ_of_le hh))
  have hfrob : frobSq F h x = 0 :=
    (mul_eq_zero.1 hterm).resolve_left
      (div_pos (pow_pos hv h) (Nat.cast_pos.2 h.factorial_pos)).ne'
  unfold frobSq at hfrob
  have hsq : ∀ i : Fin h → Fin n, derivApply F h x j (fun l => Pi.single (i l) 1) = 0 := by
    intro i
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Finset.sum_nonneg fun i _ =>
      sq_nonneg (derivApply F h x j (fun l => Pi.single (i l) 1)))).1 hfrob j (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      sq_nonneg (derivApply F h x j (fun l => Pi.single (i l) 1)))).1 h1 i (Finset.mem_univ _)
    exact (pow_eq_zero_iff two_ne_zero).1 h2
  rw [derivApply_expand]
  simp [hsq]

lemma jet_pos {n r : ℕ} (F : PolyMap n r) (q : ℕ) (hF : F.DegLE q) (hF0 : F ≠ 0) {v : ℝ}
    (hv : 0 < v) (x : Fin n → ℝ) : 0 < jet F q v x := by
  rcases (jet_nonneg F q hv.le x).eq_or_lt with hJ | hJ
  · exfalso
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hF0
    apply hj
    apply MvPolynomial.funext
    intro z
    simp only [Pi.zero_apply, map_zero]
    obtain ⟨y, hy⟩ : ∃ y : Fin n → ℝ, y = z - x := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P : Polynomial ℝ, P = MvPolynomial.aeval
        (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) (F j) := ⟨_, rfl⟩
    have hcoeff : ∀ k, P.coeff k = 0 := by
      intro k
      by_cases hk : k ≤ q
      · have h1 : iteratedDeriv k (fun t => P.eval t) 0 = 0 := by
          have hfun : (fun t => P.eval t) = fun t => MvPolynomial.eval (x + t • y) (F j) := by
            funext t
            rw [hP, eval_line]
          rw [hfun, iteratedDeriv_line (contDiff_eval (F j)) x y k]
          exact derivApply_eq_zero hv hJ.symm hk j (fun _ => y)
        simp only [iteratedDeriv_eval_poly] at h1
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
          Nat.descFactorial_self, nsmul_eq_mul] at h1
        exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 k.factorial_ne_zero)
      · rw [hP]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt ((natDegree_line_le (F j) x y).trans (hF j)) (not_le.1 hk))
    have hP0 : P = 0 := Polynomial.ext fun k => by rw [hcoeff k, Polynomial.coeff_zero]
    have hline := eval_line (F j) x y 1
    rw [← hP, hP0, Polynomial.eval_zero, one_smul, hy, add_sub_cancel] at hline
    exact hline.symm
  · exact hJ

/-! ### Assembly: Markov's inequality for `‖W‖^{-1/2}` -/

theorem small_ball {n r : ℕ} (F : PolyMap n r) (q : ℕ) (hF : F.DegLE q) (hF0 : F ≠ 0)
    (v T : ℝ) (hv : 0 < v) (hT : 0 < T) (x : Fin n → ℝ) :
    (sketchNoise n q).real {ρ | sqNorm (sketch F q v ρ.1 ρ.2 x) ≤ T} ≤
      3 ^ q * (T / jet F q v x) ^ (1 / 4 : ℝ) := by
  have hJ := jet_pos F q hF hF0 hv x
  have hWc : Continuous fun ρ : SketchNoise n q => sqNorm (sketch F q v ρ.1 ρ.2 x) :=
    continuous_sqNorm.comp ((continuous_sketch F q v).comp (continuous_id.prodMk continuous_const))
  have hS : MeasurableSet {ρ : SketchNoise n q | sqNorm (sketch F q v ρ.1 ρ.2 x) ≤ T} :=
    measurableSet_le hWc.measurable measurable_const
  have hT4 : 0 < T ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hT _
  have hnqm : Measurable fun ρ : SketchNoise n q => nq (sqNorm (sketch F q v ρ.1 ρ.2 x)) :=
    measurable_nq.comp hWc.measurable
  have hmarkov : sketchNoise n q {ρ | sqNorm (sketch F q v ρ.1 ρ.2 x) ≤ T} ≤
      ENNReal.ofReal (T ^ (1 / 4 : ℝ)) *
        ∫⁻ ρ, nq (sqNorm (sketch F q v ρ.1 ρ.2 x)) ∂sketchNoise n q := by
    rw [← lintegral_const_mul _ hnqm, ← lintegral_indicator_one hS]
    refine lintegral_mono fun ρ => ?_
    by_cases hρ : sqNorm (sketch F q v ρ.1 ρ.2 x) ≤ T
    · rw [Set.indicator_of_mem (show ρ ∈ {ρ : SketchNoise n q |
        sqNorm (sketch F q v ρ.1 ρ.2 x) ≤ T} from hρ), Pi.one_apply]
      rcases (sqNorm_nonneg (sketch F q v ρ.1 ρ.2 x)).eq_or_lt with h0 | h0
      · rw [← h0, nq_zero, ENNReal.mul_top (ENNReal.ofReal_pos.2 hT4).ne']
        exact le_top
      · rw [nq_of_pos h0, ← ENNReal.ofReal_mul hT4.le, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_neg h0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos h0 _)]
        exact Real.rpow_le_rpow h0.le hρ (by norm_num)
    · rw [Set.indicator_of_notMem (show ρ ∉ {ρ : SketchNoise n q |
        sqNorm (sketch F q v ρ.1 ρ.2 x) ≤ T} from hρ)]
      exact zero_le
  have hfin : sketchNoise n q {ρ | sqNorm (sketch F q v ρ.1 ρ.2 x) ≤ T} ≤
      ENNReal.ofReal (3 ^ q * (T / jet F q v x) ^ (1 / 4 : ℝ)) := by
    refine hmarkov.trans ?_
    refine (mul_le_mul_right (negMoment_sketch F q hv x) _).trans_eq ?_
    rw [nq_of_pos hJ, show (3 : ℝ≥0∞) ^ q = ENNReal.ofReal ((3 : ℝ) ^ q) by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 3 ^ q by positivity), ← ENNReal.ofReal_mul hT4.le]
    congr 1
    rw [Real.div_rpow hT.le hJ.le, Real.rpow_neg hJ.le]
    ring
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (by positivity) (Real.rpow_nonneg (div_nonneg hT.le hJ.le) _)) hfin

end

end GaussMixGated.ExactReal.SmallBallProof

open GaussMixGated.ExactReal GaussMixGated.ExactReal.SmallBallProof

theorem solution {n r : ℕ} (F : PolyMap n r) (q : ℕ) (hF : F.DegLE q) (hF0 : F ≠ 0)
    (v T : ℝ) (hv : 0 < v) (hT : 0 < T) (x : Fin n → ℝ) :
    (sketchNoise n q).real {ρ | sqNorm (sketch F q v ρ.1 ρ.2 x) ≤ T} ≤
      3 ^ q * (T / jet F q v x) ^ (1 / 4 : ℝ) :=
  small_ball F q hF hF0 v T hv hT x
