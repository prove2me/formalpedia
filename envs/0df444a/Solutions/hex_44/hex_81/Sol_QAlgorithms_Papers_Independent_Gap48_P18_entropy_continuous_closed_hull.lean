-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P18.entropy_continuous_closed_hull
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T02:12:48.139807+00:00
-- url     : https://prove2.me/submissions/8f3931bd-3353-4f85-9d27-9117ccf96f4d

import Definitions.hex_7a.hex_57.Def_QAlgorithms_Papers_Independent_Gap48_P18
import Theorems.hex_b1.hex_e8.Thm_QAlgorithms_Papers_Independent_Claimed50_P18_finiteEntropy_tendsto
import Theorems.hex_8a.hex_39.Thm_QAlgorithms_Papers_Independent_Claimed50_P18_finiteEntropy_mono_of_posSemidef
import Theorems.hex_7c.hex_9e.Thm_QAlgorithms_Papers_Independent_Claimed50_P18_finiteEntropy_mul_conjTranspose_eq_transpose
import Theorems.hex_34.hex_f6.Thm_QAlgorithms_Papers_Independent_Support50_P17_relativeEntropy_sum_le
/-!
# Entropy on the trace-norm closed convex hull

The finite compression identity expresses entropy plus relative entropy as cross-entropy
with a trace correction. After establishing compactness from the relative-entropy bound,
we apply Dini's theorem and extend the resulting uniform estimates by convexity.
-/

noncomputable section

open Filter Matrix MeasureTheory
open scoped Matrix ComplexOrder ENNReal Topology ComplexConjugate Matrix.Norms.L2Operator
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (State IsDensity NuclearExpansion traceSize traceClosure)

set_option maxHeartbeats 200000
set_option maxRecDepth 600

namespace EntropyClosedHull

/-! ## Trace-norm estimates and compactness -/

private abbrev compress {I : Type} (s : Finset I) (X : Matrix I I ℂ) : Matrix s s ℂ :=
  X.submatrix Subtype.val Subtype.val

private theorem compression_pos {I : Type} {X : Matrix I I ℂ}
    (hX : ∀ (s : Finset I) (z : I → ℂ),
      (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).re)
    (s : Finset I) : (compress s X).PosSemidef := by
  classical
  have hquad (z : s → ℂ) : 0 ≤ star z ⬝ᵥ (compress s X *ᵥ z) := by
    let w : I → ℂ := fun i => if hi : i ∈ s then z ⟨i, hi⟩ else 0
    have hh := hX s w
    have heq : (star z ⬝ᵥ (compress s X *ᵥ z)) =
        ∑ i ∈ s, ∑ j ∈ s, star (w i) * X i j * w j := by
      simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc, Pi.star_apply, compress,
        Matrix.submatrix_apply]
      calc
        _ = ∑ i : s, ∑ j : s, star (w i.val) * (X i.val j.val * w j.val) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          simp only [w, dif_pos i.property, dif_pos j.property]
        _ = _ := by
          have h₁ (i : I) :
              (∑ j : s, star (w i) * (X i j.val * w j.val)) =
              ∑ j ∈ s, star (w i) * (X i j * w j) :=
            Finset.sum_attach s (fun j => star (w i) * (X i j * w j))
          simp_rw [h₁]
          exact Finset.sum_attach s (fun i => ∑ j ∈ s, star (w i) * (X i j * w j))
    rw [heq]
    exact Complex.nonneg_iff.mpr ⟨hh.2, hh.1.symm⟩
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ hquad
  rw [isSymmetric_toEuclideanLin_iff.symm, LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  have hh := (Complex.nonneg_iff.mp (hquad (WithLp.ofLp v))).2
  have hreal : conj (star (WithLp.ofLp v) ⬝ᵥ (compress s X *ᵥ WithLp.ofLp v)) =
      star (WithLp.ofLp v) ⬝ᵥ (compress s X *ᵥ WithLp.ofLp v) := by
    exact Complex.conj_eq_iff_im.mpr hh.symm
  have hv : inner ℂ v ((compress s X).toEuclideanLin v) =
      star (WithLp.ofLp v) ⬝ᵥ (compress s X *ᵥ WithLp.ofLp v) := by
    change inner ℂ (WithLp.toLp 2 (WithLp.ofLp v))
      (WithLp.toLp 2 (compress s X *ᵥ WithLp.ofLp v)) = _
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [← inner_conj_symm ((compress s X).toEuclideanLin v) v, hv, hreal]
  exact hreal


private theorem psd_of_quadratic {I : Type} {X : Matrix I I ℂ}
    (hX : ∀ (s : Finset I) (z : I → ℂ),
      (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).re) : X.PosSemidef := by
  classical
  refine ⟨?_, fun z => ?_⟩
  · ext i j
    let s : Finset I := {i, j}
    have hi : i ∈ s := by simp [s]
    have hj : j ∈ s := by simp [s]
    exact (compression_pos hX s).isHermitian.apply ⟨i, hi⟩ ⟨j, hj⟩
  · have h := hX z.support z
    exact Complex.nonneg_iff.mpr ⟨h.2, h.1.symm⟩

private theorem density_psd {I : Type} {X : Matrix I I ℂ} (hX : IsDensity X) :
    X.PosSemidef := psd_of_quadratic hX.2.1

private abbrev gramCore {I : Type} {X : Matrix I I ℂ} (hX : X.PosSemidef) :
    PreInnerProductSpace.Core ℂ (I →₀ ℂ) where
  inner f g := f.sum fun i xi => g.sum fun j xj => star xi * X i j * xj
  conj_inner_symm f g := by
    rw [Finsupp.sum_comm]
    simp only [map_finsuppSum]
    apply Finsupp.sum_congr
    intro i hi
    apply Finsupp.sum_congr
    intro j hj
    rw [map_mul, map_mul, ← starRingEnd_apply, ← hX.isHermitian.apply]
    simp only [starRingEnd_apply, star_star]
    ring
  re_inner_nonneg f := (Complex.nonneg_iff.mp (hX.2 f)).1
  add_left x y z := by
    rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add, add_mul]
  smul_left x y r := by
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum, ← mul_assoc]

/-- Complete the space of finitely supported vectors for the positive form of `X`. -/
private theorem gramRepresentation {I : Type} {X : Matrix I I ℂ} (hX : X.PosSemidef) :
    ∃ (J : Type) (v : I → Hilbert J), ∀ i j,
      X i j = ∑' k, v i k * star (v j k) := by
  let := InnerProductSpace.Core.toSeminormedAddCommGroup (c := gramCore hX)
  let := InnerProductSpace.ofCore (gramCore hX)
  let v (i : I) := ((Finsupp.single i (1 : ℂ) : I →₀ ℂ) :
    UniformSpace.Completion (I →₀ ℂ))
  obtain ⟨J, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := UniformSpace.Completion (I →₀ ℂ))
  refine ⟨J, fun i => star (b.repr (v i)), fun i j => ?_⟩
  have hv : inner ℂ (v i) (v j) = X i j := by
    rw [UniformSpace.Completion.inner_coe]
    change (Finsupp.single i (1 : ℂ)).sum (fun a xa =>
      (Finsupp.single j (1 : ℂ)).sum (fun c xc => star xa * X a c * xc)) = X i j
    simp
  rw [← hv, ← b.repr.inner_map_map (v i) (v j), lp.inner_eq_tsum]
  simp [RCLike.inner_apply, lp.star_apply, mul_comm]

private theorem hilbertNormSq {I : Type} (x : Hilbert I) :
    HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) x

private theorem norm_pair_le {I : Type} (x y : Hilbert I) (i j : I) :
    ‖x i * star (y j)‖ ≤ ‖x‖ * ‖y‖ := by
  rw [norm_mul, norm_star]
  exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) x i)
    (lp.norm_apply_le_norm (by norm_num) y j) (norm_nonneg _) (norm_nonneg _)

/-- Discard zero-cost summands and enumerate the remaining support. -/
private theorem traceSize_le_series {I J : Type} {X : Matrix I I ℂ}
    (x y : J → Hilbert I) (hs : Summable (fun k => ‖x k‖ * ‖y k‖))
    (hX : ∀ i j, X i j = ∑' k, x k i * star (y k j)) :
    (Nonempty (NuclearExpansion X)) ∧
      traceSize X ≤ ENNReal.ofReal (∑' k, ‖x k‖ * ‖y k‖) := by
  classical
  let c (k : J) := ‖x k‖ * ‖y k‖
  let S := Function.support c
  have : Countable S := hs.countable_support.to_subtype
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat S
  let a : ℕ → Hilbert I := Function.extend f (fun k : S => x k) 0
  let b : ℕ → Hilbert I := Function.extend f (fun k : S => y k) 0
  have ha (k : S) : a (f k) = x k := hf.extend_apply _ _ _
  have hb (k : S) : b (f k) = y k := hf.extend_apply _ _ _
  have hz (n : ℕ) (hn : n ∉ Set.range f) : a n = 0 :=
    Function.extend_apply' _ _ _ hn
  have hnew : Summable (fun n => ‖a n‖ * ‖b n‖) := by
    refine (hf.summable_iff (fun n hn => by simp [hz n hn])).mp ?_
    change Summable (fun k : S => ‖a (f k)‖ * ‖b (f k)‖)
    have hh : Summable (fun k : S => ‖x k‖ * ‖y k‖) := hs.subtype S
    exact hh.congr fun k => by rw [ha, hb]
  have hsum : (∑' n, ‖a n‖ * ‖b n‖) = ∑' k, c k := by
    rw [← hf.tsum_eq (f := fun n => ‖a n‖ * ‖b n‖) (by
      intro n hn
      by_contra ht
      exact hn (by simp [hz n ht]))]
    simp only [ha, hb]
    exact tsum_subtype_eq_of_support_subset Set.Subset.rfl
  have heq (i j : I) : X i j = ∑' n, a n i * star (b n j) := by
    rw [hX, ← hf.tsum_eq (f := fun n => a n i * star (b n j)) (by
      intro n hn
      by_contra ht
      exact hn (by simp [hz n ht]))]
    simp only [ha, hb]
    symm
    refine tsum_subtype_eq_of_support_subset (s := S) (f := fun k => x k i * star (y k j)) ?_
    intro k hk
    contrapose! hk
    have hk' : c k = 0 := Function.notMem_support.mp hk
    exact Function.notMem_support.mpr (norm_le_zero_iff.mp
      ((norm_pair_le (x k) (y k) i j).trans_eq hk'))
  let e : NuclearExpansion X := ⟨a, b, hnew, heq⟩
  exact ⟨⟨e⟩, (iInf_le _ e).trans (le_of_eq (congrArg ENNReal.ofReal hsum))⟩

private theorem nuclear_coeff_norm_summable {I : Type} {X : Matrix I I ℂ}
    (e : NuclearExpansion X) (i j : I) :
    Summable (fun k => ‖e.left k i * star (e.right k j)‖) :=
  e.summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => norm_pair_le (e.left k) (e.right k) i j)

private theorem traceSize_add {I : Type} (X Y : Matrix I I ℂ) :
    traceSize (X + Y) ≤ traceSize X + traceSize Y := by
  classical
  change traceSize (X + Y) ≤
    (⨅ e : NuclearExpansion X, ENNReal.ofReal (∑' k, ‖e.left k‖ * ‖e.right k‖)) +
    (⨅ e : NuclearExpansion Y, ENNReal.ofReal (∑' k, ‖e.left k‖ * ‖e.right k‖))
  rw [ENNReal.iInf_add]
  refine le_iInf fun ex => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun ey => ?_
  let a : ℕ ⊕ ℕ → Hilbert I := Sum.elim ex.left ey.left
  let b : ℕ ⊕ ℕ → Hilbert I := Sum.elim ex.right ey.right
  have hcost : HasSum (fun k => ‖a k‖ * ‖b k‖)
      ((∑' k, ‖ex.left k‖ * ‖ex.right k‖) + (∑' k, ‖ey.left k‖ * ‖ey.right k‖)) :=
    HasSum.sum (f := fun k => ‖a k‖ * ‖b k‖) ex.summable.hasSum ey.summable.hasSum
  have hXY (i j : I) : (X + Y) i j = ∑' k, a k i * star (b k j) := by
    have h := HasSum.sum (f := fun k => a k i * star (b k j))
      (nuclear_coeff_norm_summable ex i j).of_norm.hasSum
      (nuclear_coeff_norm_summable ey i j).of_norm.hasSum
    rw [h.tsum_eq, Matrix.add_apply, ← ex.coefficients, ← ey.coefficients]
  refine (traceSize_le_series a b hcost.summable hXY).2.trans ?_
  rw [hcost.tsum_eq, ENNReal.ofReal_add (tsum_nonneg fun _ => by positivity)
    (tsum_nonneg fun _ => by positivity)]

private theorem traceSize_neg_le {I : Type} (X : Matrix I I ℂ) : traceSize (-X) ≤ traceSize X := by
  apply le_iInf
  intro e
  have hs : Summable (fun k => ‖-e.left k‖ * ‖e.right k‖) := by simpa using e.summable
  have hX (i j : I) : (-X) i j = ∑' k, (-e.left k) i * star (e.right k j) := by
    rw [Matrix.neg_apply, e.coefficients i j]
    simp only [lp.coeFn_neg, Pi.neg_apply, neg_mul, tsum_neg]
  simpa using (traceSize_le_series (fun k => -e.left k) e.right hs hX).2

private theorem entry_le_traceSize {I : Type} (X : Matrix I I ℂ) (i j : I) :
    ENNReal.ofReal ‖X i j‖ ≤ traceSize X := by
  apply le_iInf
  intro e
  rw [e.coefficients i j]
  apply ENNReal.ofReal_le_ofReal
  have h := nuclear_coeff_norm_summable e i j
  exact (norm_tsum_le_tsum_norm h).trans
    (h.tsum_le_tsum (fun _ => norm_pair_le _ _ _ _) e.summable)

private theorem traceSize_pair {I : Type} (x y : Hilbert I) :
    traceSize (fun i j => x i * star (y j)) ≤ ENNReal.ofReal (‖x‖ * ‖y‖) := by
  have h := traceSize_le_series (X := fun i j => x i * star (y j))
    (fun _ : Unit => x) (fun _ : Unit => y) (hasSum_fintype _).summable (fun i j => by simp)
  simpa using h.2

private theorem traceSize_zero {I : Type} : traceSize (0 : Matrix I I ℂ) = 0 := by
  apply le_antisymm _ bot_le
  change traceSize (fun (_ _ : I) => (0 : ℂ)) ≤ 0
  simpa using traceSize_pair (0 : Hilbert I) (0 : Hilbert I)

private theorem traceSize_sum {I K : Type} (s : Finset K) (X : K → Matrix I I ℂ) :
    traceSize (∑ k ∈ s, X k) ≤ ∑ k ∈ s, traceSize (X k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [traceSize_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (traceSize_add _ _).trans (add_le_add_right ih _)

private theorem stateCoefficients_continuous {I : Type} (i j : I) :
    Continuous (fun X : State I => X.coefficients i j) := by
  rw [continuous_iff_continuousAt]
  intro X
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let U : Set (State I) := {Y | traceSize (Y.coefficients - X.coefficients) < ENNReal.ofReal ε}
  have ho : IsOpen U := TopologicalSpace.isOpen_generateFrom_of_mem ⟨X, ε, hε, rfl⟩
  have hm : X ∈ U := by
    change traceSize (X.coefficients - X.coefficients) < _
    simpa [traceSize_zero] using ENNReal.ofReal_pos.mpr hε
  filter_upwards [ho.mem_nhds hm] with Y hY
  rw [dist_eq_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp ((entry_le_traceSize _ i j).trans_lt hY)

private theorem state_t2 {I : Type} : T2Space (State I) := by
  let f (X : State I) : I → I → ℂ := X.coefficients
  have hf : Function.Injective f := by
    intro X Y h
    cases X
    cases Y
    congr
  exact T2Space.of_injective_continuous hf (continuous_pi fun i =>
    continuous_pi fun j => stateCoefficients_continuous i j)

private def cutMatrix {I : Type} (s : Finset I) (X : Matrix I I ℂ) : Matrix I I ℂ := by
  classical
  exact fun i j => if i ∈ s ∧ j ∈ s then X i j else 0

private theorem traceSize_cut_sub_le {I : Type} (s : Finset I) (X Y : Matrix I I ℂ) :
    traceSize (cutMatrix s X - cutMatrix s Y) ≤
      ∑ i ∈ s, ∑ j ∈ s, ENNReal.ofReal ‖X i j - Y i j‖ := by
  classical
  let E (i j : I) : Matrix I I ℂ := fun a b =>
    (lp.single (E := fun _ : I => ℂ) 2 i (X i j - Y i j)) a *
      star ((lp.single (E := fun _ : I => ℂ) 2 j 1) b)
  have eij (i j a b : I) : E i j a b = if a = i then (if b = j then X i j - Y i j else 0) else 0 := by
    by_cases ha : a = i <;> by_cases hb : b = j <;> simp [E, lp.single_apply, Pi.single_apply, ha, hb]
  have he : cutMatrix s X - cutMatrix s Y = ∑ i ∈ s, ∑ j ∈ s, E i j := by
    ext a b
    have hinner (i : I) : (∑ j ∈ s, E i j a b) =
        if a = i then (if b ∈ s then X i b - Y i b else 0) else 0 := by
      by_cases h : a = i
      · simp only [eij, if_pos h]
        rw [Finset.sum_ite_eq]
      · simp [eij, h]
    simp only [Matrix.sub_apply, Matrix.sum_apply, hinner, cutMatrix]
    rw [Finset.sum_ite_eq]
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> simp [ha, hb]
  rw [he]
  refine (traceSize_sum _ _).trans (Finset.sum_le_sum fun i _ =>
    (traceSize_sum _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  unfold E
  refine (traceSize_pair _ _).trans ?_
  rw [lp.norm_single, lp.norm_single, norm_one, mul_one] <;> norm_num

open QAlgorithms.Papers.Independent.Gap48.P18
  (setChiCapacity FiniteEnsembleOn measureHolevo meanCoefficients)
open QAlgorithms.Papers.Independent.Frontier18.P07 (GeneralizedEnsemble extendedRelativeEntropyNats)

private def mass {I : Type} (s : Finset I) (X : Matrix I I ℂ) : ℝ := ∑ i ∈ s, (X i i).re

private theorem trace_compress {I : Type} (s : Finset I) (X : Matrix I I ℂ) :
    (compress s X).trace.re = mass s X := by
  simpa [Matrix.trace, Complex.re_sum, mass] using
    (Finset.sum_attach s (fun i => (X i i).re))

private theorem mass_le_one {I : Type} (X : State I) (s : Finset I) : mass s X.coefficients ≤ 1 := by
  have h := density_psd X.density
  rw [← X.density.2.2.2]
  exact X.density.2.2.1.sum_le_tsum s fun i _ => (Complex.nonneg_iff.mp (h.diag_nonneg (i := i))).1

private theorem holderTwo : ((2 : ℝ≥0∞).toReal).HolderConjugate ((2 : ℝ≥0∞).toReal) := by
  simpa using Real.HolderConjugate.two_two

private theorem gram_diag {I J : Type} {X : Matrix I I ℂ} (v : I → Hilbert J)
    (hv : ∀ i j, X i j = ∑' k, v i k * star (v j k)) (i : I) : (X i i).re = ‖v i‖ ^ 2 := by
  rw [hv]
  have h : Summable (fun k => v i k * star (v i k)) := by
    apply Summable.of_norm
    simpa only [norm_mul, norm_star] using lp.summable_mul holderTwo (v i) (v i)
  change Complex.reCLM (∑' k, v i k * star (v i k)) = _
  rw [Complex.reCLM.map_tsum h]
  calc
    (∑' k, Complex.reCLM (v i k * star (v i k))) = ∑' k, ‖v i k‖ ^ 2 := by
      apply tsum_congr
      intro k
      change (v i k * conj (v i k)).re = _
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    _ = _ := (hilbertNormSq (v i)).tsum_eq

private theorem gram_entry_le {I J : Type} {X : Matrix I I ℂ} (v : I → Hilbert J)
    (hv : ∀ i j, X i j = ∑' k, v i k * star (v j k)) (i j : I) :
    ‖X i j‖ ≤ ‖v i‖ * ‖v j‖ := by
  rw [hv]
  have hs := lp.summable_mul holderTwo (v i) (v j)
  simp only [← norm_star (v j _), ← norm_mul] at hs
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  simpa only [norm_mul, norm_star] using lp.tsum_mul_le_mul_norm' holderTwo (v i) (v j)

private theorem state_entry_le_one {I : Type} (ρ : State I) (i j : I) :
    ‖ρ.coefficients i j‖ ≤ 1 := by
  obtain ⟨J, v, hv⟩ := gramRepresentation (density_psd ρ.density)
  have hvle (i : I) : ‖v i‖ ≤ 1 := by
    have h := mass_le_one ρ ({i} : Finset I)
    simp only [mass, Finset.sum_singleton, gram_diag v hv] at h
    nlinarith [norm_nonneg (v i)]
  exact (gram_entry_le v hv i j).trans (by simpa using mul_le_mul (hvle i) (hvle j) (norm_nonneg _) (by norm_num))

/-- Exchange the two indices of a square-summable family to form Hilbert-space columns. -/
private theorem gram_columns {I J : Type} (v : I → Hilbert J)
    (hs : Summable (fun i => ‖v i‖ ^ 2)) :
    ∃ c : J → Hilbert I, (∀ i k, c k i = v i k) ∧
      HasSum (fun k => ‖c k‖ ^ 2) (∑' i, ‖v i‖ ^ 2) := by
  let f (p : I × J) := ‖v p.1 p.2‖ ^ 2
  have hf : Summable f := by
    apply (summable_prod_of_nonneg (f := f) (fun _ => sq_nonneg _)).2
    refine ⟨fun i => (hilbertNormSq (v i)).summable, ?_⟩
    simpa only [f, (hilbertNormSq (v _)).tsum_eq] using hs
  let g (p : J × I) := ‖v p.2 p.1‖ ^ 2
  have hg : Summable g := ((Equiv.prodComm J I).summable_iff (f := f)).2 hf
  let c (k : J) : Hilbert I := ⟨fun i => v i k, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hg.prod_factor k)⟩
  have hc (k : J) : (∑' i, g (k, i)) = ‖c k‖ ^ 2 := (hilbertNormSq (c k)).tsum_eq
  refine ⟨c, fun _ _ => rfl, ?_⟩
  have hs' : Summable (fun k => ‖c k‖ ^ 2) := by
    simpa only [hc] using ((summable_prod_of_nonneg (f := g) (fun _ => sq_nonneg _)).mp hg).2
  convert hs'.hasSum using 1
  calc
    (∑' i, ‖v i‖ ^ 2) = ∑' i, ∑' k, f (i, k) := by
      simp only [f, (hilbertNormSq (v _)).tsum_eq]
    _ = ∑' p, f p := (hf.tsum_prod' fun i => (hilbertNormSq (v i)).summable).symm
    _ = ∑' p, g p := ((Equiv.prodComm J I).tsum_eq f).symm
    _ = ∑' k, ‖c k‖ ^ 2 := by rw [hg.tsum_prod' hg.prod_factor]; simp only [hc]

private theorem psd_traceClass {I : Type} {X : Matrix I I ℂ} (hX : X.PosSemidef)
    (hs : Summable (fun i => (X i i).re)) : Nonempty (NuclearExpansion X) := by
  obtain ⟨J, v, hv⟩ := gramRepresentation hX
  rw [show (fun i => (X i i).re) = (fun i => ‖v i‖ ^ 2) from funext (gram_diag v hv)] at hs
  obtain ⟨c, hc, hsum⟩ := gram_columns v hs
  exact (traceSize_le_series c c (by simpa [pow_two] using hsum.summable)
    (fun i j => by simpa only [hc] using hv i j)).1

/-- Splitting the Gram representation into retained and discarded coordinates
bounds the discarded part by the square root of its diagonal mass. -/
private theorem traceSize_sub_cut {I : Type} {X : Matrix I I ℂ} (hX : X.PosSemidef)
    (hs : Summable (fun i => (X i i).re)) (htr : (∑' i, (X i i).re) = 1) (s : Finset I) :
    traceSize (X - cutMatrix s X) ≤ ENNReal.ofReal (2 * √(1 - mass s X)) ∧
      traceSize (cutMatrix s X - X) ≤ ENNReal.ofReal (2 * √(1 - mass s X)) := by
  classical
  obtain ⟨J, v, hv⟩ := gramRepresentation hX
  let t (i : I) : Hilbert J := if i ∈ s then 0 else v i
  let u (i : I) : Hilbert J := if i ∈ s then v i else 0
  have hs' : HasSum (fun i => ‖v i‖ ^ 2) 1 := by simpa only [← gram_diag v hv] using htr ▸ hs.hasSum
  have ht : HasSum (fun i => ‖t i‖ ^ 2) (1 - mass s X) := by
    have hfn : (fun i => ‖t i‖ ^ 2) = {i | i ∉ s}.indicator (fun i => (X i i).re) := by
      funext i
      by_cases hi : i ∈ s <;> simp [t, hi, gram_diag v hv]
    rw [hfn]
    let f (i : I) := (X i i).re
    let S : Set I := {i | i ∉ s}
    have hsS : Summable (S.indicator f) := (summable_subtype_iff_indicator).mp (hs.subtype S)
    change HasSum (S.indicator f) _
    convert hsS.hasSum using 1
    rw [← tsum_subtype S f]
    have he := hs.sum_add_tsum_subtype_compl s
    change mass s X + (∑' i : S, f i.val) = _ at he
    rw [htr] at he
    linarith
  have hu : HasSum (fun i => ‖u i‖ ^ 2) (mass s X) := by
    have hfn : (fun i => ‖u i‖ ^ 2) = (s : Set I).indicator (fun i => (X i i).re) := by
      funext i
      by_cases hi : i ∈ s <;> simp [u, hi, gram_diag v hv]
    rw [hfn]
    let f (i : I) := (X i i).re
    have hsS : Summable ((s : Set I).indicator f) :=
      summable_subtype_iff_indicator.mp (hs.subtype (s : Set I))
    change HasSum ((s : Set I).indicator f) _
    convert hsS.hasSum using 1
    rw [← tsum_subtype (s : Set I) f]
    exact (Finset.tsum_subtype s f).symm
  obtain ⟨a, ha, hsa⟩ := gram_columns v hs'.summable
  obtain ⟨b, hb, hsb⟩ := gram_columns t ht.summable
  obtain ⟨c, hc, hsc⟩ := gram_columns u hu.summable
  rw [hs'.tsum_eq] at hsa
  rw [ht.tsum_eq] at hsb
  rw [hu.tsum_eq] at hsc
  have hmass : mass s X ≤ 1 := by
    rw [← htr]
    exact hs.sum_le_tsum s fun i _ => (Complex.nonneg_iff.mp (hX.diag_nonneg (i := i))).1
  have bound (x y : J → Hilbert I) {r q : ℝ} (hx : HasSum (fun k => ‖x k‖ ^ 2) r)
      (hy : HasSum (fun k => ‖y k‖ ^ 2) q) :
      traceSize (fun i j => ∑' k, x k i * star (y k j)) ≤ ENNReal.ofReal (√r * √q) := by
    have H := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
      (fun k => norm_nonneg (x k)) (fun k => norm_nonneg (y k))
      (by simpa only [Real.rpow_two] using hx.summable)
      (by simpa only [Real.rpow_two] using hy.summable)
    have hH : (∑' k, ‖x k‖ * ‖y k‖) ≤ √r * √q := by
      simpa [Real.sqrt_eq_rpow, Real.rpow_two, hx.tsum_eq, hy.tsum_eq] using H.2
    exact (traceSize_le_series _ _ H.1 (fun _ _ => rfl)).2.trans (ENNReal.ofReal_le_ofReal hH)
  let U : Matrix I I ℂ := fun i j => ∑' k, b k i * star (a k j)
  let V : Matrix I I ℂ := fun i j => ∑' k, c k i * star (b k j)
  have heq : X - cutMatrix s X = U + V := by
    ext i j
    rw [Matrix.sub_apply, Matrix.add_apply]
    dsimp only [U, V]
    simp only [ha, hb, hc, cutMatrix]
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [t, u, hi, hj, hv]
  have hab := bound b a hsb hsa
  have hcb := bound c b hsc hsb
  have hR : √(1 - mass s X) * √1 + √(mass s X) * √(1 - mass s X) ≤ 2 * √(1 - mass s X) := by
    have h := Real.sqrt_le_sqrt hmass
    rw [Real.sqrt_one] at h ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (Real.sqrt_nonneg (1 - mass s X))]
  have hadd : ENNReal.ofReal (√(1 - mass s X) * √1) +
      ENNReal.ofReal (√(mass s X) * √(1 - mass s X)) ≤ ENNReal.ofReal (2 * √(1 - mass s X)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hR
  have hmain : traceSize (X - cutMatrix s X) ≤ ENNReal.ofReal (2 * √(1 - mass s X)) := by
    rw [heq]
    exact (traceSize_add _ _).trans ((add_le_add hab hcb).trans hadd)
  exact ⟨hmain, (by rw [← neg_sub]; exact (traceSize_neg_le _).trans hmain)⟩
/-- The compact coefficientwise closure maps continuously into the trace-norm states. -/
private theorem isCompact_closure_of_tight {I : Type} (B : Set (State I))
    (hB : ∀ ε : ℝ, 0 < ε → ∃ s : Finset I, ∀ ρ ∈ B, 1 - ε ≤ mass s ρ.coefficients) :
    IsCompact (closure B) := by
  classical
  let C : Set (Matrix I I ℂ) := closure (State.coefficients '' B)
  have hentry_cont (i j : I) : Continuous (fun X : Matrix I I ℂ => X i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hmass_cont (s : Finset I) : Continuous (mass s : Matrix I I ℂ → ℝ) := by
    unfold mass
    exact continuous_finsetSum _ fun i _ => Complex.continuous_re.comp (hentry_cont i i)
  have hcompact : IsCompact C := by
    let disk : Set ℂ := Metric.closedBall 0 1
    let row : Set (I → ℂ) := {u | ∀ j, u j ∈ disk}
    have hrow : IsCompact row := isCompact_pi_infinite (s := fun _ => disk) (fun _ => isCompact_closedBall _ _)
    let box : Set (I → I → ℂ) := {u | ∀ i, u i ∈ row}
    have hball : IsCompact box := isCompact_pi_infinite (s := fun _ => row) (fun _ => hrow)
    refine hball.of_isClosed_subset isClosed_closure (closure_minimal ?_ ?_)
    · rintro _ ⟨ρ, hρ, rfl⟩ i j
      simpa [disk, Metric.mem_closedBall, dist_zero_right] using state_entry_le_one ρ i j
    · have heq : (box : Set (I → I → ℂ)) = ⋂ i, ⋂ j, {X | X i j ∈ disk} := by
        ext X
        simp [box, row]
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        Metric.isClosed_closedBall.preimage (hentry_cont i j)
  have hquad {X : Matrix I I ℂ} (hX : X ∈ C) (s : Finset I) (z : I → ℂ) :
      (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).re := by
    let Q (Y : Matrix I I ℂ) := ∑ i ∈ s, ∑ j ∈ s, star (z i) * Y i j * z j
    have hcont : Continuous Q := by
      unfold Q
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (continuous_const.mul (hentry_cont i j)).mul continuous_const
    have hc : IsClosed {Y | (Q Y).im = 0 ∧ 0 ≤ (Q Y).re} :=
      (isClosed_eq (Complex.continuous_im.comp hcont) continuous_const).inter
        (isClosed_le continuous_const (Complex.continuous_re.comp hcont))
    exact closure_minimal (by rintro _ ⟨ρ, _, rfl⟩; exact ρ.density.2.1 s z) hc hX
  have hupper (X : C) (s : Finset I) : mass s X.val ≤ 1 :=
    closure_minimal (by rintro _ ⟨ρ, _, rfl⟩; exact mass_le_one ρ s)
      (isClosed_le (hmass_cont s) continuous_const) X.property
  have hlower (ε : ℝ) (hε : 0 < ε) : ∃ s : Finset I, ∀ X : C, 1 - ε ≤ mass s X.val := by
    obtain ⟨s, hs⟩ := hB ε hε
    exact ⟨s, fun X => closure_minimal (by rintro _ ⟨ρ, hρ, rfl⟩; exact hs ρ hρ)
      (isClosed_le continuous_const (hmass_cont s)) X.property⟩
  have hpsd (X : C) : X.val.PosSemidef := psd_of_quadratic (hquad X.property)
  have hsummable (X : C) : Summable (fun i => (X.val i i).re) :=
    summable_of_sum_le (fun i => (Complex.nonneg_iff.mp ((hpsd X).diag_nonneg (i := i))).1)
      (hupper X)
  have htrace (X : C) : (∑' i, (X.val i i).re) = 1 := by
    apply le_antisymm ((hsummable X).tsum_le_of_sum_le (hupper X))
    by_contra! hlt
    let ε := (1 - ∑' i, (X.val i i).re) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨s, hs⟩ := hlower ε hε
    have h := (hsummable X).sum_le_tsum s (fun i _ =>
      (Complex.nonneg_iff.mp ((hpsd X).diag_nonneg (i := i))).1)
    change mass s X.val ≤ _ at h
    have := (hs X).trans h
    dsimp [ε] at this
    linarith
  let f (X : C) : State I :=
    ⟨X.val, psd_traceClass (hpsd X) (hsummable X), hquad X.property, hsummable X, htrace X⟩
  have hf : Continuous f := by
    change @Continuous C (State I) _ (TopologicalSpace.generateFrom _) f
    rw [continuous_generateFrom_iff]
    rintro V ⟨ρ, r, hr, rfl⟩
    rw [isOpen_iff_mem_nhds]
    intro X hX
    change traceSize (X.val - ρ.coefficients) < ENNReal.ofReal r at hX
    have hgap : ∃ d : ℝ, 0 < d ∧
        traceSize (X.val - ρ.coefficients) + ENNReal.ofReal d < ENNReal.ofReal r := by
      let a := traceSize (X.val - ρ.coefficients)
      have ha : a ≠ ⊤ := ne_top_of_lt hX
      have ha_lt : a.toReal < r := (ENNReal.lt_ofReal_iff_toReal_lt ha).mp hX
      let d := (r - a.toReal) / 2
      have hd : 0 < d := by dsimp [d]; linarith
      refine ⟨d, hd, ?_⟩
      change a + _ < _
      have heq : ENNReal.ofReal a.toReal = a := ENNReal.ofReal_toReal ha
      have heq' : a + ENNReal.ofReal d = ENNReal.ofReal (a.toReal + d) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hd.le, heq]
      rw [heq']
      dsimp [d]
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith)
    obtain ⟨d, hd, hgap⟩ := hgap
    let ε := (d / 8) ^ 2
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨s, hs⟩ := hlower ε hε
    have htail (Y : C) : ENNReal.ofReal (2 * √(1 - mass s Y.val)) ≤ ENNReal.ofReal (d / 4) := by
      apply ENNReal.ofReal_le_ofReal
      have hb := Real.sqrt_le_sqrt (show 1 - mass s Y.val ≤ ε by linarith [hs Y])
      rw [show √ε = d / 8 from Real.sqrt_sq (by positivity)] at hb
      linarith
    let g (Y : C) := ∑ i ∈ s, ∑ j ∈ s, ‖Y.val i j - X.val i j‖
    have hg : Continuous g := by
      unfold g
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (((hentry_cont i j).comp continuous_subtype_val).sub continuous_const).norm
    have hgX : g X = 0 := by simp [g]
    have hnear : ∀ᶠ Y in 𝓝 X, g Y < d / 4 :=
      hg.continuousAt.eventually_mem (s := Set.Iio (d / 4))
        (isOpen_Iio.mem_nhds (show g X < d / 4 by rw [hgX]; positivity))
    filter_upwards [hnear] with Y hY
    have h1 := (traceSize_sub_cut (hpsd Y) (hsummable Y) (htrace Y) s).1.trans (htail Y)
    have h3 := (traceSize_sub_cut (hpsd X) (hsummable X) (htrace X) s).2.trans (htail X)
    have h2 := traceSize_cut_sub_le s Y.val X.val
    have hgs : (∑ i ∈ s, ∑ j ∈ s, ENNReal.ofReal ‖Y.val i j - X.val i j‖) = ENNReal.ofReal (g Y) := by
      simp only [g, ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    rw [hgs] at h2
    have h2' := h2.trans (ENNReal.ofReal_le_ofReal hY.le)
    have hyx : traceSize (Y.val - X.val) ≤ ENNReal.ofReal d := by
      calc
        _ = traceSize (((Y.val - cutMatrix s Y.val) + (cutMatrix s Y.val - cutMatrix s X.val)) +
            (cutMatrix s X.val - X.val)) := by congr 1; abel
        _ ≤ (ENNReal.ofReal (d / 4) + ENNReal.ofReal (d / 4)) + ENNReal.ofReal (d / 4) :=
          (traceSize_add _ _).trans (add_le_add ((traceSize_add _ _).trans (add_le_add h1 h2')) h3)
        _ ≤ _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
    change traceSize (Y.val - ρ.coefficients) < _
    rw [show Y.val - ρ.coefficients = (Y.val - X.val) + (X.val - ρ.coefficients) by abel]
    exact ((traceSize_add _ _).trans (add_le_add_left hyx _)).trans_lt (by simpa [add_comm] using hgap)
  have hc : IsCompact (Set.range f) := by
    have := isCompact_iff_compactSpace.mp hcompact
    exact isCompact_range hf
  have hsub : B ⊆ Set.range f := by
    intro ρ hρ
    refine ⟨⟨ρ.coefficients, subset_closure ⟨ρ, hρ, rfl⟩⟩, ?_⟩
    cases ρ
    rfl
  have : T2Space (State I) := state_t2
  exact hc.of_isClosed_subset isClosed_closure (closure_minimal hsub hc.isClosed)

open QAlgorithms.Papers.Independent.Frontier18.P07
  (finiteEntropy finiteRelativeEntropy extendedEntropyNats extendedRelativeEntropyNats)
open QAlgorithms.Papers.Independent.Gap48.P18
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy IsSupported)
open QAlgorithms.Papers.Independent.Claimed50.P18
  (finiteEntropy_tendsto finiteEntropy_mono_of_posSemidef finiteEntropy_mul_conjTranspose_eq_transpose)
open QAlgorithms.Papers.Independent.Support50.P17 (relativeEntropy_sum_le)


section FiniteEntropy

-- The spectral trace identities follow the finite-matrix calculation in the
-- workspace proof of `Intakethird100.P81.quantum_pinsker`.

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem spectral_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  rw [hA.cfc_eq]
  rfl

private theorem trace_unitary {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ))
    (X : Matrix n n ℂ) : (U * X * star U).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, (Unitary.mem_iff.mp hU).1, one_mul]

private theorem trace_diag_mul (X : Matrix n n ℂ) (a : n → ℝ) :
    (X * diagonal (fun i => (a i : ℂ))).trace.re = ∑ i, (X i i).re * a i := by
  simp [Matrix.trace, Matrix.mul_diagonal, Complex.mul_re]

private theorem col_normSq {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (j : n) :
    ∑ i, Complex.normSq (U i j) = 1 := by
  have h := congrArg (fun M : Matrix n n ℂ => (M j j).re) (Unitary.mem_iff.mp hU).1
  simpa [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, mul_comm, Complex.mul_conj] using h

private theorem row_normSq {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (i : n) :
    ∑ j, Complex.normSq (U i j) = 1 := by
  have h := congrArg (fun M : Matrix n n ℂ => (M i i).re) (Unitary.mem_iff.mp hU).2
  simpa [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, Complex.mul_conj] using h

private theorem diag_in_basis {U V : Matrix n n ℂ} {A : Matrix n n ℂ} {r : n → ℝ}
    (hA : A = U * diagonal (fun i => (r i : ℂ)) * star U) (j : n) :
    ((star V * A * V) j j).re = ∑ i, r i * Complex.normSq ((star U * V) i j) := by
  let C := star U * V
  have h : star V * A * V = star C * diagonal (fun i => (r i : ℂ)) * C := by
    rw [hA]
    simp only [C, star_mul, star_star, mul_assoc]
  rw [h, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal, Matrix.star_apply]
  change ((starRingEnd ℂ (C i j) * (r i : ℂ)) * C i j).re = _
  rw [mul_comm _ (r i : ℂ), mul_assoc, mul_comm _ (C i j), Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re]

omit [DecidableEq n] in
private theorem trace_rotate (U X Y : Matrix n n ℂ) :
    (star U * X * U * Y).trace = (X * (U * Y * star U)).trace := by
  calc
    _ = (star U * (X * (U * Y))).trace := by simp only [mul_assoc]
    _ = ((X * (U * Y)) * star U).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [mul_assoc]

omit [DecidableEq n] in
private theorem sum_row_weight {k : Type*} [Fintype k] (f : n → ℝ) (w : n × k → ℝ)
    (hw : ∀ i, ∑ j, w (i, j) = 1) : ∑ p, f p.1 * w p = ∑ i, f i := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hw, mul_one]

omit [DecidableEq n] in
private theorem sum_col_weight {k : Type*} [Fintype k] (f : k → ℝ) (w : n × k → ℝ)
    (hw : ∀ j, ∑ i, w (i, j) = 1) : ∑ p, f p.2 * w p = ∑ j, f j := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hw, mul_one]

private theorem scaledLogLower (r s K : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hK : 0 < K) (hzero : s = 0 → r = 0) :
    Real.log K * r - K * s ≤ r * (Real.log r - Real.log s) - r := by
  rcases hr.eq_or_lt with rfl | hr
  · simpa using (mul_nonneg hK.le hs : 0 ≤ K * s)
  have hs : 0 < s := lt_of_le_of_ne hs (fun h => hr.ne' (hzero h.symm))
  have ht := Real.log_le_sub_one_of_pos (div_pos (mul_pos hK hs) hr)
  rw [Real.log_div (mul_ne_zero hK.ne' hs.ne') hr.ne', Real.log_mul hK.ne' hs.ne'] at ht
  have hh := mul_le_mul_of_nonneg_right ht hr.le
  simp only [sub_mul, div_mul_cancel₀ _ hr.ne', one_mul] at hh
  nlinarith only [hh]

/-- A scalar logarithm estimate averaged over the two spectral bases. -/
private theorem relativeEntropy_raw_lower (ρ σ : Matrix n n ℂ) (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (K : ℝ) (hK : 0 < K) (hker : IsSupported ρ σ) :
    Real.log K * ρ.trace.re - K * σ.trace.re ≤
      (ρ * cfc Real.log ρ - ρ * cfc Real.log σ - ρ).trace.re := by
  let U : Matrix n n ℂ := hρ.isHermitian.eigenvectorUnitary
  let V : Matrix n n ℂ := hσ.isHermitian.eigenvectorUnitary
  let r := hρ.isHermitian.eigenvalues
  let s := hσ.isHermitian.eigenvalues
  have hU : U ∈ unitary (Matrix n n ℂ) := hρ.isHermitian.eigenvectorUnitary.property
  have hV : V ∈ unitary (Matrix n n ℂ) := hσ.isHermitian.eigenvectorUnitary.property
  have hρform : ρ = U * diagonal (fun i => (r i : ℂ)) * star U := hρ.isHermitian.spectral_theorem
  have hσform : σ = V * diagonal (fun j => (s j : ℂ)) * star V := hσ.isHermitian.spectral_theorem
  have hr : ∀ i, 0 ≤ r i := hρ.eigenvalues_nonneg
  have hs : ∀ j, 0 ≤ s j := hσ.eigenvalues_nonneg
  let C := star U * V
  let w (ij : n × n) := Complex.normSq (C ij.1 ij.2)
  have hC : C ∈ unitary (Matrix n n ℂ) := (unitary _).mul_mem (Unitary.star_mem hU) hV
  have hrow (i : n) : ∑ j, w (i, j) = 1 := row_normSq hC i
  have hcol (j : n) : ∑ i, w (i, j) = 1 := col_normSq hC j
  have hsupp (ij : n × n) (hj : s ij.2 = 0) : r ij.1 * w ij = 0 := by
    let v : n → ℂ := ⇑(hσ.isHermitian.eigenvectorBasis ij.2)
    have hv : v ∈ LinearMap.ker σ.mulVecLin := by
      change σ *ᵥ v = 0
      rw [hσ.isHermitian.mulVec_eigenvectorBasis ij.2]
      change s ij.2 • v = 0
      rw [hj, zero_smul]
    have hρv : ρ *ᵥ v = 0 := hker hv
    have hUv : (star U * ρ) *ᵥ v = 0 := by
      rw [← Matrix.mulVec_mulVec, hρv, Matrix.mulVec_zero]
    have hrot : star U * ρ = diagonal (fun i => (r i : ℂ)) * star U := by
      rw [hρform, ← mul_assoc, ← mul_assoc, (Unitary.mem_iff.mp hU).1, one_mul]
    have hvform : V *ᵥ Pi.single ij.2 (1 : ℂ) = v :=
      hσ.isHermitian.eigenvectorUnitary_mulVec ij.2
    rw [hrot, ← hvform, Matrix.mulVec_mulVec, mul_assoc, Matrix.mulVec_single_one] at hUv
    have hcoord : (r ij.1 : ℂ) * C ij.1 ij.2 = 0 := by
      simpa only [Matrix.col_apply, Matrix.diagonal_mul, Pi.zero_apply] using congrFun hUv ij.1
    rcases mul_eq_zero.mp hcoord with h | h
    · exact mul_eq_zero.mpr (Or.inl (Complex.ofReal_eq_zero.mp h))
    · simp [w, h]
  have hlogρ : (ρ * cfc Real.log ρ).trace.re =
      ∑ i, r i * Real.log (r i) := by
    rw [spectral_cfc hρ.isHermitian]
    change (ρ * (U * diagonal (fun j => (Real.log (r j) : ℂ)) * star U)).trace.re = _
    rw [← trace_rotate, trace_diag_mul]
    have hi : star U * U = 1 := (Unitary.mem_iff.mp hU).1
    have heq : star U * ρ * U = diagonal (fun i => (r i : ℂ)) := by
      calc
        _ = (star U * U) * diagonal (fun i => (r i : ℂ)) * (star U * U) := by
          rw [hρform]
          simp only [mul_assoc]
        _ = _ := by simp [hi]
    simp [heq]
  have hlogσ : (ρ * cfc Real.log σ).trace.re = ∑ ij : n × n, (r ij.1 * Real.log (s ij.2)) * w ij := by
    rw [spectral_cfc hσ.isHermitian]
    change (ρ * (V * diagonal (fun j => (Real.log (s j) : ℂ)) * star V)).trace.re = _
    rw [← trace_rotate, trace_diag_mul, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [diag_in_basis (V := V) hρform, Finset.sum_mul, mul_right_comm]
    rfl
  have hrtrace : ∑ i, r i = ρ.trace.re := by
    simpa [Complex.re_sum] using (congrArg Complex.re hρ.isHermitian.trace_eq_sum_eigenvalues).symm
  have hstrace : ∑ i, s i = σ.trace.re := by
    simpa [Complex.re_sum] using (congrArg Complex.re hσ.isHermitian.trace_eq_sum_eigenvalues).symm
  have hsum : (∑ ij : n × n, (Real.log K * r ij.1 - K * s ij.2) * w ij) ≤
      ∑ ij : n × n, (r ij.1 * (Real.log (r ij.1) - Real.log (s ij.2)) - r ij.1) * w ij := by
    apply Finset.sum_le_sum
    intro ij _
    by_cases hzero : w ij = 0
    · simp [hzero]
    · exact mul_le_mul_of_nonneg_right
        (scaledLogLower (r ij.1) (s ij.2) K (hr _) (hs _) hK
          (fun h => (mul_eq_zero.mp (hsupp ij h)).resolve_right hzero))
        (Complex.normSq_nonneg _)
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib] at hsum
  simp only [mul_assoc (Real.log K), mul_assoc K, ← Finset.mul_sum] at hsum
  rw [sum_row_weight r w hrow, sum_col_weight s w hcol,
    sum_row_weight (fun i => r i * Real.log (r i)) w hrow, hrtrace, hstrace] at hsum
  simpa only [Matrix.trace_sub, Complex.sub_re, hlogρ, hlogσ] using hsum

end FiniteEntropy

section FiniteCalculus

attribute [local instance] Classical.decEq

private theorem interpolate_finite (f : ℝ → ℝ) {S : Set ℝ} (hS : S.Finite) :
    ∃ q : Polynomial ℝ, Set.EqOn q.eval f S := by
  refine ⟨Lagrange.interpolate hS.toFinset id f, fun x hx => ?_⟩
  exact Lagrange.eval_interpolate_at_node f (fun _ _ _ _ e => e) (hS.mem_toFinset.mpr hx)

private theorem cfc_xlogx {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    cfc (fun x : ℝ => x * Real.log x) A = A * cfc Real.log A := by
  calc
    _ = cfc (id : ℝ → ℝ) A * cfc Real.log A :=
      cfc_mul id Real.log A continuousOn_id (A.finite_real_spectrum.continuousOn Real.log)
    _ = _ := congrArg (fun B => B * cfc Real.log A) (cfc_id ℝ A hA.isSelfAdjoint)

private def blockHom {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    (Matrix ι ι ℂ × Matrix κ κ ℂ) →ₐ[ℝ] Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ where
  toFun x := fromBlocks x.1 0 0 x.2
  map_zero' := by ext i j; cases i <;> cases j <;> rfl
  map_one' := fromBlocks_one
  map_add' x y := by simp [fromBlocks_add]
  map_mul' x y := by simp [fromBlocks_multiply]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_one, Prod.snd_one]
    simpa only [smul_zero, fromBlocks_one] using
      (fromBlocks_smul r (1 : Matrix ι ι ℂ) (0 : Matrix ι κ ℂ) (0 : Matrix κ ι ℂ) 1).symm

private theorem cfc_blocks {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (f : ℝ → ℝ) {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    cfc f (fromBlocks A 0 0 B) = fromBlocks (cfc f A) 0 0 (cfc f B) := by
  let φ := blockHom (ι := ι) (κ := κ)
  let C := fromBlocks A 0 0 B
  have hC : C.IsHermitian := by
    simp [C, IsHermitian, fromBlocks_conjTranspose, hA.eq, hB.eq]
  obtain ⟨q, hq⟩ := interpolate_finite f
    ((A.finite_real_spectrum.union B.finite_real_spectrum).union C.finite_real_spectrum)
  have ha : cfc f A = q.aeval A :=
    (cfc_congr fun x hx => (hq (Or.inl (Or.inl hx))).symm).trans (cfc_polynomial q A hA)
  have hb : cfc f B = q.aeval B :=
    (cfc_congr fun x hx => (hq (Or.inl (Or.inr hx))).symm).trans (cfc_polynomial q B hB)
  have hc : cfc f C = q.aeval C :=
    (cfc_congr fun x hx => (hq (Or.inr hx)).symm).trans (cfc_polynomial q C hC)
  change cfc f C = φ (cfc f A, cfc f B)
  rw [ha, hb, hc]
  change q.aeval (φ (A, B)) = φ (q.aeval A, q.aeval B)
  rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_prod_apply]

open scoped MatrixOrder

private theorem finiteEntropy_eq {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    finiteEntropy A = QAlgorithms.Papers.Independent.Frontier18.P01.finiteEntropy A := by
  unfold finiteEntropy QAlgorithms.Papers.Independent.Frontier18.P01.finiteEntropy
  rw [cfc_xlogx _ hA.isHermitian]
  congr 1
  ring

private theorem sqrt_gram {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) : CFC.sqrt A * (CFC.sqrt A)ᴴ = A := by
  rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq, ← sq, CFC.sq_sqrt A hA.nonneg]

/-- Homogeneous entropy is increasing under compression to a coordinate subspace. -/
private theorem finiteEntropy_compress {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.PosSemidef)
    (f : m → n) (hf : Function.Injective f) :
    finiteEntropy (A.submatrix f f) ≤ finiteEntropy A := by
  classical
  let R := CFC.sqrt A
  have hR : Rᴴ = R := (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have hRA : R * Rᴴ = A := sqrt_gram hA
  let W := R.submatrix f id
  have hW : W * Wᴴ = A.submatrix f f := by
    simp only [W, conjTranspose_submatrix]
    rw [← Matrix.submatrix_mul R Rᴴ f id f Function.bijective_id, hRA]
  let P : Matrix n n ℂ := diagonal fun i => if i ∈ Set.range f then 1 else 0
  have hprod : Wᴴ * W = Rᴴ * P * R := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [W, conjTranspose_submatrix, Matrix.submatrix_apply, id_eq,
      Matrix.mul_diagonal, P, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    let fs : Finset n := Finset.univ.map ⟨f, hf⟩
    have hmem (x : n) : x ∈ fs ↔ x ∈ Set.range f := by simp [fs]
    calc
      _ = ∑ x ∈ fs, (if x ∈ Set.range f then Rᴴ i x else 0) * R x j := by
        rw [Finset.sum_map]
        simp
      _ = ∑ x, (if x ∈ Set.range f then Rᴴ i x else 0) * R x j :=
        Finset.sum_subset (Finset.subset_univ _) (by
          intro x _ hx
          simp [(hmem x).not.mp hx])
      _ = _ := by simp only [ite_mul, zero_mul]
  have hle : (A - Wᴴ * W).PosSemidef := by
    have hp : (1 - P).PosSemidef := by
      dsimp only [P]
      rw [show (1 : Matrix n n ℂ) = diagonal (fun _ : n => (1 : ℂ)) by simp,
        diagonal_sub]
      apply PosSemidef.diagonal
      intro i
      by_cases hi : i ∈ Set.range f <;> simp [hi]
    have heq : A - Wᴴ * W = Rᴴ * (1 - P) * R := by
      rw [hprod, mul_sub, sub_mul, mul_one]
      congr 1
      rw [hR] at hRA ⊢
      exact hRA.symm
    rw [heq]
    exact hp.conjTranspose_mul_mul_same R
  have hgram (X : Matrix m n ℂ) : Xᵀ * Xᵀᴴ = (Xᴴ * X)ᵀ := by
    rw [transpose_mul, transpose_conjTranspose]
    rfl
  have hgramR : Rᵀ * Rᵀᴴ = Aᵀ := by
    rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.transpose.eq, ← transpose_mul]
    simpa only [hR] using congrArg Matrix.transpose hRA
  have hswap := finiteEntropy_mul_conjTranspose_eq_transpose W
  have hswapR := finiteEntropy_mul_conjTranspose_eq_transpose R
  rw [hW, hgram] at hswap
  rw [hRA, hgramR] at hswapR
  rw [finiteEntropy_eq (hA.submatrix f), finiteEntropy_eq hA, hswap, hswapR]
  exact finiteEntropy_mono_of_posSemidef (posSemidef_conjTranspose_mul_self W).transpose
    (by simpa only [transpose_sub] using hle.transpose)

private def entropyRaw {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℝ :=
  A.trace.re * Real.log A.trace.re - (A * cfc Real.log A).trace.re

private def relativeRaw {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) : ℝ :=
  (A * cfc Real.log A - A * cfc Real.log B + B - A).trace.re

private theorem entropyRaw_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : 0 ≤ entropyRaw A := by
  let r : n → ℝ := hA.isHermitian.eigenvalues
  have htr : A.trace.re = ∑ i, r i := by
    simpa [Complex.re_sum] using congrArg Complex.re hA.isHermitian.trace_eq_sum_eigenvalues
  have hf : (A * cfc Real.log A).trace.re = ∑ i, r i * Real.log (r i) := by
    rw [← cfc_xlogx _ hA.isHermitian, spectral_cfc hA.isHermitian,
      trace_unitary hA.isHermitian.eigenvectorUnitary.property]
    simp [r, Complex.re_sum]
  have hr : ∀ i, 0 ≤ r i := hA.eigenvalues_nonneg
  unfold entropyRaw
  rw [hf, sub_nonneg]
  conv_rhs => rw [htr, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rcases (hr i).eq_or_lt with hz | hz
  · simp [← hz]
  have hle : r i ≤ ∑ j, r j := Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hz hle) hz.le

private theorem relativeRaw_bound {n : Type} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hs : IsSupported A B) {K : ℝ} (hK : 0 < K) :
    Real.log K * A.trace.re - K * B.trace.re + B.trace.re ≤ relativeRaw A B := by
  have h := relativeEntropy_raw_lower A B hA hB K hK hs
  simp only [relativeRaw, Matrix.trace_sub, Matrix.trace_add, Complex.sub_re,
    Complex.add_re] at h ⊢
  linarith

private theorem relativeRaw_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hs : IsSupported A B) : 0 ≤ relativeRaw A B := by
  simpa using relativeRaw_bound hA hB hs (K := 1) zero_lt_one

private theorem relativeEntropy_trace_lower {n : Type} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {K : ℝ} (hK : 0 < K) :
    ENNReal.ofReal (Real.log K * A.trace.re - K * B.trace.re) ≤ finiteRelativeEntropy A B := by
  classical
  by_cases hs : IsSupported A B
  · rw [show finiteRelativeEntropy A B = ENNReal.ofReal (relativeRaw A B) by
      simp [finiteRelativeEntropy, relativeRaw, IsSupported] at hs ⊢
      exact hs]
    exact ENNReal.ofReal_le_ofReal <| (le_add_of_nonneg_right
      (Complex.nonneg_iff.mp hB.trace_nonneg).1).trans (relativeRaw_bound hA hB hs hK)
  · simp [finiteRelativeEntropy, show ¬ B.mulVecLin.ker ≤ A.mulVecLin.ker from hs]

end FiniteCalculus
section RelativeCompression

open scoped MatrixOrder
attribute [local instance] Classical.decEq

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private theorem supported_iff {A B : Matrix n n ℂ} :
    IsSupported A B ↔ ∀ x, B *ᵥ x = 0 → A *ᵥ x = 0 := by
  rfl

private theorem supported_scale {A B : Matrix n n ℂ} {r : ℝ} (hr : r ≠ 0) :
    IsSupported (r • A) (r • B) ↔ IsSupported A B := by
  simp only [supported_iff, smul_mulVec, smul_eq_zero, hr, false_or]

private theorem mul_support_cfc {A B : Matrix n n ℂ} (hB : B.IsHermitian)
    (hs : IsSupported A B) : A * cfc (fun x : ℝ => if x = 0 then 0 else 1) B = A := by
  let U : Matrix n n ℂ := hB.eigenvectorUnitary
  have hU : U ∈ unitary (Matrix n n ℂ) := hB.eigenvectorUnitary.property
  rw [spectral_cfc hB]
  change A * (U * diagonal (fun i => ((if hB.eigenvalues i = 0 then 0 else 1 : ℝ) : ℂ)) * Uᴴ) = A
  rw [← mul_assoc, ← mul_assoc]
  have heq : (A * U) * diagonal (fun i => ((if hB.eigenvalues i = 0 then 0 else 1 : ℝ) : ℂ)) = A * U := by
    ext i j
    rw [Matrix.mul_diagonal]
    by_cases hj : hB.eigenvalues j = 0
    · have hv : B *ᵥ (fun k => U k j) = 0 := by
        change B *ᵥ ⇑(hB.eigenvectorBasis j) = 0
        rw [hB.mulVec_eigenvectorBasis, hj, zero_smul]
      have hz := congrFun (supported_iff.mp hs _ hv) i
      change (∑ k, A i k * U k j) = 0 at hz
      simp [hj, Matrix.mul_apply, hz]
    · simp [hj]
  have hu : U * Uᴴ = 1 := (Unitary.mem_iff.mp hU).2
  rw [heq, mul_assoc, hu, mul_one]

private theorem supported_log_scale {A B : Matrix n n ℂ} (hB : B.IsHermitian)
    (hs : IsSupported A B) {r : ℝ} (hr : r ≠ 0) :
    A * cfc Real.log (r • B) = A * cfc Real.log B + Real.log r • A := by
  let e : ℝ → ℝ := fun x => if x = 0 then 0 else 1
  have hf (x : ℝ) : Real.log (r * x) = Real.log x + Real.log r * e x := by
    by_cases hx : x = 0
    · simp [e, hx]
    · rw [Real.log_mul hr hx]
      simp [e, hx, add_comm]
  rw [← cfc_comp_const_mul r Real.log B
      ((B.finite_real_spectrum.image _).continuousOn _) hB.isSelfAdjoint]
  simp_rw [hf]
  rw [cfc_add (a := B) Real.log (fun x => Real.log r * e x)
    (B.finite_real_spectrum.continuousOn _) (B.finite_real_spectrum.continuousOn _),
    cfc_const_mul (Real.log r) e B (B.finite_real_spectrum.continuousOn _),
    Matrix.mul_add, Matrix.mul_smul, mul_support_cfc hB hs]

private def coreRelative (A B : Matrix n n ℂ) : ℝ :=
  (A * cfc Real.log A - A * cfc Real.log B).trace.re

private theorem coreRelative_scale {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hs : IsSupported A B) {r : ℝ} (hr : r ≠ 0) :
    coreRelative (r • A) (r • B) = r * coreRelative A B := by
  unfold coreRelative
  rw [Matrix.smul_mul, Matrix.smul_mul, supported_log_scale hA (show IsSupported A A from le_refl _) hr,
    supported_log_scale hB hs hr, ← smul_sub, add_sub_add_right_eq_sub,
    Matrix.trace_smul, Complex.real_smul, Complex.mul_re]
  simp

private theorem relativeEntropy_eq_core {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hs : IsSupported A B) : relativeEntropy A B = (coreRelative A B : EReal) := by
  simp [relativeEntropy, hs, cfc_xlogx A hA, coreRelative]

private theorem supported_conj_iff {A B U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) :
    IsSupported (U * A * Uᴴ) (U * B * Uᴴ) ↔ IsSupported A B := by
  have hs : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  have hinj (x : n → ℂ) (hx : U *ᵥ x = 0) : x = 0 := by
    have h := congrArg (fun y => Uᴴ *ᵥ y) hx
    simpa only [mulVec_mulVec, mulVec_zero, hs, one_mulVec] using h
  simp only [supported_iff, ← mulVec_mulVec]
  constructor
  · intro h x hx
    have heq : Uᴴ *ᵥ (U *ᵥ x) = x := by rw [mulVec_mulVec, hs, one_mulVec]
    have h' := h (U *ᵥ x) (by rw [heq, hx, mulVec_zero])
    rw [heq] at h'
    exact hinj _ h'
  · intro h x hx
    rw [h _ (hinj _ hx), mulVec_zero]

private theorem coreRelative_conj {A B U : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hU : U ∈ unitary (Matrix n n ℂ)) : coreRelative (U * A * Uᴴ) (U * B * Uᴴ) = coreRelative A B := by
  let u : unitary (Matrix n n ℂ) := ⟨U, hU⟩
  let φ := Unitary.conjStarAlgAut ℝ (Matrix n n ℂ) u
  have hmap (M : Matrix n n ℂ) (hM : M.IsHermitian) :
      cfc Real.log (φ M) = φ (cfc Real.log M) := by
    exact (φ.toStarAlgHom.map_cfc _ M (M.finite_real_spectrum.continuousOn _)
      φ.toStarAlgHom.toAlgHom.toLinearMap.continuous_of_finiteDimensional hM.isSelfAdjoint
      (hM.isSelfAdjoint.map φ)).symm
  change coreRelative (φ A) (φ B) = coreRelative A B
  unfold coreRelative
  rw [hmap A hA, hmap B hB, ← map_mul, ← map_mul, ← map_sub]
  exact congrArg Complex.re (trace_unitary hU _)

private theorem coreRelative_and_trace_blocks {k : Type} [Fintype k] [DecidableEq k]
    {A B : Matrix m m ℂ} {C D : Matrix k k ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hC : C.IsHermitian) (hD : D.IsHermitian) :
    relativeRaw (fromBlocks A 0 0 C) (fromBlocks B 0 0 D) = relativeRaw A B + relativeRaw C D := by
  unfold relativeRaw
  rw [cfc_blocks _ hA hC, cfc_blocks _ hB hD]
  simp [fromBlocks_multiply, Matrix.trace, Fintype.sum_sum_type, Matrix.sub_apply, Matrix.add_apply]
  ring

private def pinched {k l : Type} (A : Matrix (k ⊕ l) (k ⊕ l) ℂ) : Matrix (k ⊕ l) (k ⊕ l) ℂ :=
  fromBlocks A.toBlocks₁₁ 0 0 A.toBlocks₂₂

private def flipDiag {k l : Type} [DecidableEq k] [DecidableEq l] : Matrix (k ⊕ l) (k ⊕ l) ℂ :=
  diagonal (Sum.elim (fun _ : k => 1) (fun _ : l => -1))

private theorem flipDiag_selfAdjoint {k l : Type} [DecidableEq k] [DecidableEq l] :
    (flipDiag : Matrix (k ⊕ l) (k ⊕ l) ℂ)ᴴ = flipDiag := by
  rw [flipDiag, diagonal_conjTranspose]
  congr 1
  funext i
  cases i <;> simp

private theorem flipDiag_unitary {k l : Type} [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] :
    (flipDiag : Matrix (k ⊕ l) (k ⊕ l) ℂ) ∈ unitary (Matrix (k ⊕ l) (k ⊕ l) ℂ) := by
  have h : (flipDiag : Matrix (k ⊕ l) (k ⊕ l) ℂ) * flipDiag = 1 := by
    simp only [flipDiag, diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      cases i <;> simp
    · simp [hij, Matrix.one_apply_ne]
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩ <;>
    simpa only [star_eq_conjTranspose, flipDiag_selfAdjoint] using h

private theorem add_flip_eq {k l : Type} [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l]
    (A : Matrix (k ⊕ l) (k ⊕ l) ℂ) : A + flipDiag * A * flipDiagᴴ = (2 : ℝ) • pinched A := by
  rw [flipDiag_selfAdjoint]
  unfold flipDiag
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Complex.real_smul]
  cases i <;> cases j <;> simp [pinched, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂] <;> ring

private theorem supported_submatrix {A B : Matrix n n ℂ} (hB : B.PosSemidef)
    (hs : IsSupported A B) (f : m → n) :
    IsSupported (A.submatrix f f) (B.submatrix f f) := by
  classical
  let V : Matrix n m ℂ := (1 : Matrix n n ℂ).submatrix id f
  have hv (M : Matrix n n ℂ) : M.submatrix f f = Vᴴ * M * V := by
    simp only [V, conjTranspose_submatrix, conjTranspose_one]
    have hl : (1 : Matrix n n ℂ).submatrix f id * M = M.submatrix f id := by
      simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
        (one_submatrix_mul f (Equiv.refl n) M)
    rw [hl]
    simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp, submatrix_submatrix,
      Function.comp_id] using (mul_submatrix_one (Equiv.refl n) f (M.submatrix f id)).symm
  rw [supported_iff, hv A, hv B]
  intro x hx
  have hq : star (V *ᵥ x) ⬝ᵥ (B *ᵥ (V *ᵥ x)) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hx, dotProduct_zero]
  have hB' := (hB.dotProduct_mulVec_zero_iff _).mp hq
  rw [← mulVec_mulVec, ← mulVec_mulVec, supported_iff.mp hs _ hB', mulVec_zero]

private theorem fromBlocks_supported {k l : Type} [Fintype k] [Fintype l] [DecidableEq k]
    [DecidableEq l] {A B : Matrix k k ℂ} {C D : Matrix l l ℂ}
    (h₁ : IsSupported A B) (h₂ : IsSupported C D) :
    IsSupported (fromBlocks A 0 0 C) (fromBlocks B 0 0 D) := by
  simp only [supported_iff] at h₁ h₂ ⊢
  intro x hx
  have h₁' : B *ᵥ (x ∘ Sum.inl) = 0 := by
    funext i
    simpa [mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hx (Sum.inl i)
  have h₂' : D *ᵥ (x ∘ Sum.inr) = 0 := by
    funext i
    simpa [mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hx (Sum.inr i)
  funext i
  cases i with
  | inl i => simpa [mulVec, dotProduct, Fintype.sum_sum_type] using congrFun (h₁ _ h₁') i
  | inr i => simpa [mulVec, dotProduct, Fintype.sum_sum_type] using congrFun (h₂ _ h₂') i

private theorem relativeEntropy_inl {k l : Type} [Fintype k] [Fintype l] [DecidableEq k]
    [DecidableEq l] {A B : Matrix (k ⊕ l) (k ⊕ l) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    finiteRelativeEntropy A.toBlocks₁₁ B.toBlocks₁₁ ≤ finiteRelativeEntropy A B := by
  classical
  by_cases hs : IsSupported A B
  · have hs₁ : IsSupported A.toBlocks₁₁ B.toBlocks₁₁ := supported_submatrix hB hs Sum.inl
    have hs₂ : IsSupported A.toBlocks₂₂ B.toBlocks₂₂ := supported_submatrix hB hs Sum.inr
    have hp : IsSupported (pinched A) (pinched B) := fromBlocks_supported hs₁ hs₂
    let U : Matrix (k ⊕ l) (k ⊕ l) ℂ := flipDiag
    have hU : U ∈ unitary (Matrix (k ⊕ l) (k ⊕ l) ℂ) := flipDiag_unitary
    let sA : Bool → Matrix (k ⊕ l) (k ⊕ l) ℂ := fun t => if t then U * A * Uᴴ else A
    let sB : Bool → Matrix (k ⊕ l) (k ⊕ l) ℂ := fun t => if t then U * B * Uᴴ else B
    have hsA (t : Bool) : (sA t).PosSemidef := by
      cases t
      · exact hA
      · exact hA.mul_mul_conjTranspose_same U
    have hsB (t : Bool) : (sB t).PosSemidef := by
      cases t
      · exact hB
      · exact hB.mul_mul_conjTranspose_same U
    have hsum := relativeEntropy_sum_le Finset.univ sA sB (fun t _ => hsA t) (fun t _ => hsB t)
      (fun t _ => by cases t <;> simp [sA, sB, supported_conj_iff hU, hs])
    have hSA : ∑ t, sA t = (2 : ℝ) • pinched A := by
      simpa [Fintype.sum_bool, sA, U, add_comm] using add_flip_eq A
    have hSB : ∑ t, sB t = (2 : ℝ) • pinched B := by
      simpa [Fintype.sum_bool, sB, U, add_comm] using add_flip_eq B
    have hAs : (pinched A).IsHermitian := by
      have h₁ : A.toBlocks₁₁.IsHermitian := (hA.submatrix Sum.inl).isHermitian
      have h₂ : A.toBlocks₂₂.IsHermitian := (hA.submatrix Sum.inr).isHermitian
      simp [pinched, Matrix.IsHermitian, fromBlocks_conjTranspose, h₁.eq, h₂.eq]
    have hBs : (pinched B).IsHermitian := by
      have h₁ : B.toBlocks₁₁.IsHermitian := (hB.submatrix Sum.inl).isHermitian
      have h₂ : B.toBlocks₂₂.IsHermitian := (hB.submatrix Sum.inr).isHermitian
      simp [pinched, Matrix.IsHermitian, fromBlocks_conjTranspose, h₁.eq, h₂.eq]
    rw [hSA, hSB, relativeEntropy_eq_core (hAs.smul (by simp : star (2 : ℝ) = 2))
      ((supported_scale (by norm_num : (2 : ℝ) ≠ 0)).mpr hp),
      coreRelative_scale hAs hBs hp (by norm_num)] at hsum
    simp only [Fintype.sum_bool, sA, sB, Bool.false_eq_true, if_false, if_true] at hsum
    rw [relativeEntropy_eq_core hA.isHermitian hs,
      relativeEntropy_eq_core (isHermitian_mul_mul_conjTranspose U hA.isHermitian)
        ((supported_conj_iff hU).mpr hs), coreRelative_conj hA.isHermitian hB.isHermitian hU,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hsum
    have tr_pinched (X : Matrix (k ⊕ l) (k ⊕ l) ℂ) : (pinched X).trace = X.trace := by
      simp [pinched, trace, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]
    have hdiff : relativeRaw (pinched A) (pinched B) ≤ relativeRaw A B := by
      simp only [relativeRaw, Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re,
        tr_pinched]
      simp only [coreRelative, Matrix.trace_sub, Complex.sub_re] at hsum
      linarith
    have hadd := coreRelative_and_trace_blocks (hA.submatrix Sum.inl).isHermitian
      (hB.submatrix Sum.inl).isHermitian (hA.submatrix Sum.inr).isHermitian (hB.submatrix Sum.inr).isHermitian
    have hneg := relativeRaw_nonneg (hA.submatrix Sum.inr) (hB.submatrix Sum.inr) hs₂
    simp only [finiteRelativeEntropy, show _ ≤ _ from hs₁, show _ ≤ _ from hs, if_pos]
    apply ENNReal.ofReal_le_ofReal
    exact (le_add_of_nonneg_right hneg).trans (hadd.symm.le.trans hdiff)
  · simp [finiteRelativeEntropy, IsSupported] at hs ⊢
    simp [hs]

private theorem relativeEntropy_reindex {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (e : m ≃ n) :
    finiteRelativeEntropy (A.submatrix e e) (B.submatrix e e) = finiteRelativeEntropy A B := by
  classical
  let φ : Matrix n n ℂ →⋆ₐ[ℝ] Matrix m m ℂ :=
    { (reindexAlgEquiv ℝ ℂ e.symm).toAlgHom with
      map_star' := fun M => (conjTranspose_reindex e.symm e.symm M).symm }
  change finiteRelativeEntropy (φ A) (φ B) = _
  have hs : IsSupported (φ A) (φ B) ↔ IsSupported A B := by
    simp only [supported_iff]
    change (∀ x, B.submatrix e e *ᵥ x = 0 → A.submatrix e e *ᵥ x = 0) ↔ _
    simp only [submatrix_mulVec_equiv]
    constructor
    · intro h x hx
      have hx' := h (x ∘ e) (by simp [Function.comp_assoc, hx])
      exact (e.surjective.injective_comp_right) (by simpa [Function.comp_assoc] using hx')
    · intro h x hx
      rw [h _ (e.surjective.injective_comp_right (by simpa using hx))]
      rfl
  have hc (M : Matrix n n ℂ) (hM : M.IsHermitian) : cfc Real.log (φ M) = φ (cfc Real.log M) :=
    (φ.map_cfc _ M (M.finite_real_spectrum.continuousOn _)
      φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional hM.isSelfAdjoint
      (hM.isSelfAdjoint.map φ)).symm
  unfold finiteRelativeEntropy
  change (if IsSupported (φ A) (φ B) then _ else _) = (if IsSupported A B then _ else _)
  have htr (X : Matrix n n ℂ) : (φ X).trace = X.trace := by
    change (∑ i : m, X (e i) (e i)) = ∑ i : n, X i i
    exact e.sum_comp fun i => X i i
  have he : (φ A * φ (cfc Real.log A) - φ A * φ (cfc Real.log B) + φ B - φ A).trace =
      (A * cfc Real.log A - A * cfc Real.log B + B - A).trace := by
    simpa only [map_mul, map_sub, map_add] using htr (A * cfc Real.log A - A * cfc Real.log B + B - A)
  rw [hs, hc A hA, hc B hB, he]

private theorem relativeEntropy_compress {A B : Matrix n n ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (f : m → n) (hf : Function.Injective f) :
    finiteRelativeEntropy (A.submatrix f f) (B.submatrix f f) ≤ finiteRelativeEntropy A B := by
  classical
  let e : (m ⊕ {i : n // i ∉ Set.range f}) ≃ n :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range f))
  have hl (i : m) : e (Sum.inl i) = f i := rfl
  have hm := relativeEntropy_inl (hA.submatrix e) (hB.submatrix e)
  rw [relativeEntropy_reindex hA.isHermitian hB.isHermitian e] at hm
  have he (X : Matrix n n ℂ) : (X.submatrix e e).toBlocks₁₁ = X.submatrix f f := by
    ext i j
    simp [Matrix.toBlocks₁₁, hl]
  rwa [he, he] at hm

end RelativeCompression
section Hull

attribute [local instance] Classical.decEq

variable {I : Type}

private theorem diag_nonneg_state (ρ : State I) (i : I) : 0 ≤ (ρ.coefficients i i).re :=
  (Complex.nonneg_iff.mp ((density_psd ρ.density).diag_nonneg (i := i))).1

private theorem mass_mono_state (ρ : State I) : Monotone (mass · ρ.coefficients) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => diag_nonneg_state ρ i)

private theorem mass_tendsto (ρ : State I) :
    Tendsto (mass · ρ.coefficients) atTop (𝓝 1) :=
  ρ.density.2.2.2 ▸ ρ.density.2.2.1.hasSum

private theorem tight_of_relative_bound (A : Set (State I)) (σ : State I)
    (M : ℝ≥0∞) (hM : M < ⊤) (hA : ∀ ρ ∈ A, stateRelativeEntropyNats ρ σ ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∃ s : Finset I, ∀ ρ ∈ A, 1 - ε ≤ mass s ρ.coefficients := by
  classical
  intro ε hε
  let K := Real.exp ((M.toReal + 2) / ε)
  have hK : 0 < K := Real.exp_pos _
  have hlog : Real.log K * ε = M.toReal + 2 := by
    rw [Real.log_exp, div_mul_cancel₀ _ hε.ne']
  have hlogpos : 0 < Real.log K := by
    rw [Real.log_exp]
    positivity
  have hσtail : 1 - K⁻¹ < 1 := sub_lt_self _ (inv_pos.mpr hK)
  obtain ⟨s, hs⟩ := ((mass_tendsto σ).eventually (lt_mem_nhds hσtail)).exists
  refine ⟨s, fun ρ hρ => ?_⟩
  by_contra! hρs
  let f (i : I) := (ρ.coefficients i i).re
  have hf : Summable f := ρ.density.2.2.1
  have ht : ε < ∑' i : {i // i ∉ s}, f i := by
    have he := hf.sum_add_tsum_subtype_compl s
    rw [show (∑' i, f i) = 1 from ρ.density.2.2.2] at he
    change mass s ρ.coefficients + _ = 1 at he
    linarith
  obtain ⟨t, ht⟩ := ((hf.subtype {i | i ∉ s}).hasSum.eventually (lt_mem_nhds ht)).exists
  let t' := t.map ⟨Subtype.val, Subtype.val_injective⟩
  have hdisj : Disjoint s t' := Finset.disjoint_left.mpr fun i hi hit => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hit
    exact j.property hi
  have hmass : ε < mass t' ρ.coefficients := by simpa [mass, t', f] using ht
  have hσmass : mass t' σ.coefficients < K⁻¹ := by
    have hb := mass_le_one σ (s ∪ t')
    change ∑ i ∈ s ∪ t', (σ.coefficients i i).re ≤ 1 at hb
    rw [Finset.sum_union hdisj] at hb
    change mass s σ.coefficients + mass t' σ.coefficients ≤ 1 at hb
    change 1 - K⁻¹ < mass s σ.coefficients at hs
    linarith
  have hrel := relativeEntropy_trace_lower (compression_pos ρ.density.2.1 t')
    (compression_pos σ.density.2.1 t') hK
  rw [trace_compress, trace_compress] at hrel
  have hbound : finiteRelativeEntropy (compress t' ρ.coefficients) (compress t' σ.coefficients) ≤ M :=
    (le_iSup (fun s : Finset I =>
      finiteRelativeEntropy (compress s ρ.coefficients) (compress s σ.coefficients)) t').trans (hA ρ hρ)
  have hlog' := mul_lt_mul_of_pos_left hmass hlogpos
  have hsmall := mul_lt_mul_of_pos_left hσmass hK
  rw [hlog] at hlog'
  rw [mul_inv_cancel₀ hK.ne'] at hsmall
  exact not_lt_of_ge (hrel.trans hbound) <| by
    rw [ENNReal.lt_ofReal_iff_toReal_lt hM.ne]
    linarith

private theorem traceClosure_subset_closure {S : Set (Matrix I I ℂ)} : traceClosure S ⊆ closure S := by
  intro X hX
  have hh (n : ℕ) : ∃ Y ∈ S, traceSize (X - Y) < ENNReal.ofReal (1 / (↑n + 1 : ℝ)) :=
    hX _ (by positivity)
  choose Y hY hnear using hh
  refine mem_closure_of_tendsto (f := Y) (b := atTop) ?_ (Eventually.of_forall hY)
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro j
  have hb (n : ℕ) : ‖Y n i j - X i j‖ ≤ 1 / (↑n + 1 : ℝ) := by
    rw [norm_sub_rev]
    have he := (entry_le_traceSize (X - Y n) i j).trans_lt (hnear n)
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp he).le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hb tendsto_one_div_add_atTop_nhds_zero_nat

private theorem closed_convex_bound {A : Set (State I)} {ρ : State I}
    (hρ : ρ ∈ stateClosedConvexHull A) {C : Set (Matrix I I ℂ)}
    (hc : IsClosed C) (hv : Convex ℝ C) (hA : ∀ τ ∈ A, τ.coefficients ∈ C) :
    ρ.coefficients ∈ C :=
  by
    have hsub : State.coefficients '' A ⊆ C := by
      rintro _ ⟨τ, hτ, rfl⟩
      exact hA τ hτ
    exact closure_minimal (convexHull_min hsub hv) hc (traceClosure_subset_closure hρ)

private theorem compress_continuous (s : Finset I) :
    Continuous (compress s : Matrix I I ℂ → Matrix s s ℂ) :=
  continuous_matrix fun i j => continuous_id.matrix_elem i.val j.val

private theorem coeff_continuous : Continuous (State.coefficients : State I → Matrix I I ℂ) :=
  continuous_matrix fun i j => stateCoefficients_continuous i j

private def compressLinear (s : Finset I) : Matrix I I ℂ →ₗ[ℝ] Matrix s s ℂ where
  toFun := compress s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def massLinear (s : Finset I) : Matrix I I ℂ →ₗ[ℝ] ℝ :=
  (Complex.reLm.comp (Matrix.traceLinearMap s ℝ ℂ)).comp (compressLinear s)

private theorem massLinear_apply (s : Finset I) (X : Matrix I I ℂ) :
    massLinear s X = mass s X := trace_compress s X

private theorem massLinear_continuous (s : Finset I) : Continuous (massLinear s) :=
  Complex.continuous_re.comp (compress_continuous s).matrix_trace

private def energyLinear (σ : State I) (s : Finset I) : Matrix I I ℂ →ₗ[ℝ] ℝ :=
  -(Complex.reLm.comp (Matrix.traceLinearMap s ℝ ℂ)).comp
    ((LinearMap.mulRight ℝ (cfc Real.log (compress s σ.coefficients))).comp (compressLinear s))

private theorem energyLinear_apply (σ : State I) (s : Finset I) (X : Matrix I I ℂ) :
    energyLinear σ s X = -((compress s X) * cfc Real.log (compress s σ.coefficients)).trace.re := rfl

private theorem energyLinear_continuous (σ : State I) (s : Finset I) :
    Continuous (energyLinear σ s) := by
  change Continuous (fun X => energyLinear σ s X)
  simp only [energyLinear_apply]
  exact (Complex.continuous_re.comp ((compress_continuous s).matrix_mul continuous_const).matrix_trace).neg

private def allSupported (σ : State I) (A : Set (State I)) : Prop :=
  ∀ ρ ∈ A, ∀ s : Finset I, IsSupported (compress s ρ.coefficients) (compress s σ.coefficients)

private theorem allSupported_of_finite (σ : State I) (A : Set (State I))
    (hA : ∀ ρ ∈ A, stateRelativeEntropyNats ρ σ < ⊤) : allSupported σ A := by
  classical
  intro ρ hρ s
  by_contra h
  have he : finiteRelativeEntropy (compress s ρ.coefficients) (compress s σ.coefficients) = ⊤ := by
    simp [finiteRelativeEntropy, show ¬ _ ≤ _ from h]
  have hle : finiteRelativeEntropy (compress s ρ.coefficients) (compress s σ.coefficients) ≤
      stateRelativeEntropyNats ρ σ := by
    unfold stateRelativeEntropyNats extendedRelativeEntropyNats
    exact le_iSup (fun t : Finset I =>
      finiteRelativeEntropy (compress t ρ.coefficients) (compress t σ.coefficients)) s
  rw [he] at hle
  exact not_le_of_gt (hA ρ hρ) hle

set_option maxHeartbeats 600000 in
private theorem allSupported_hull (σ : State I) (A : Set (State I)) (hA : allSupported σ A) :
    allSupported σ (stateClosedConvexHull A) := by
  classical
  intro ρ hρ s
  rw [supported_iff]
  intro v hv
  let L : Matrix I I ℂ →ₗ[ℝ] (s → ℂ) :=
    { toFun := fun X => compress s X *ᵥ v
      map_add' := fun X Y => add_mulVec _ _ _
      map_smul' := fun r X => by
        change (r • compress s X) *ᵥ v = r • (compress s X *ᵥ v)
        exact smul_mulVec r (compress s X) v }
  have hL : Continuous L := by
    change Continuous (fun X : Matrix I I ℂ => compress s X *ᵥ v)
    exact (compress_continuous s).matrix_mulVec continuous_const
  have hclosed : IsClosed ((L.ker : Submodule ℝ (Matrix I I ℂ)) : Set (Matrix I I ℂ)) :=
    by
      change IsClosed {X | L X = 0}
      exact isClosed_eq hL continuous_const
  exact closed_convex_bound hρ hclosed L.ker.convex
    (fun τ hτ => supported_iff.mp (hA τ hτ s) _ hv)

private def entropyApprox (s : Finset I) (ρ : State I) : ℝ := entropyRaw (compress s ρ.coefficients)
private def relativeApprox (σ : State I) (s : Finset I) (ρ : State I) : ℝ :=
  relativeRaw (compress s ρ.coefficients) (compress s σ.coefficients)

private theorem entropyApprox_eq (s : Finset I) (ρ : State I) :
    ENNReal.ofReal (entropyApprox s ρ) = finiteEntropy (compress s ρ.coefficients) := rfl

private theorem relativeApprox_eq {σ ρ : State I} {s : Finset I}
    (hs : IsSupported (compress s ρ.coefficients) (compress s σ.coefficients)) :
    ENNReal.ofReal (relativeApprox σ s ρ) = finiteRelativeEntropy (compress s ρ.coefficients)
      (compress s σ.coefficients) := by
  unfold finiteRelativeEntropy
  rw [if_pos (show _ ≤ _ from hs)]
  rfl

private theorem entropyApprox_nonneg (s : Finset I) (ρ : State I) : 0 ≤ entropyApprox s ρ :=
  entropyRaw_nonneg (compression_pos ρ.density.2.1 s)

private theorem relativeApprox_nonneg {σ ρ : State I} {s : Finset I}
    (hs : IsSupported (compress s ρ.coefficients) (compress s σ.coefficients)) :
    0 ≤ relativeApprox σ s ρ :=
  relativeRaw_nonneg (compression_pos ρ.density.2.1 s) (compression_pos σ.density.2.1 s) hs

private theorem entropyApprox_mono (ρ : State I) : Monotone (entropyApprox · ρ) := by
  intro s t h
  let f : s → t := fun i => ⟨i.val, h i.property⟩
  apply (ENNReal.ofReal_le_ofReal_iff (entropyApprox_nonneg t ρ)).mp
  rw [entropyApprox_eq, entropyApprox_eq]
  exact finiteEntropy_compress _ (compression_pos ρ.density.2.1 t) f (fun _ _ h => Subtype.ext (congrArg (fun i : t => i.val) h))

private theorem relativeApprox_mono (σ ρ : State I)
    (hs : ∀ s : Finset I, IsSupported (compress s ρ.coefficients) (compress s σ.coefficients)) :
    Monotone (relativeApprox σ · ρ) := by
  intro s t h
  let f : s → t := fun i => ⟨i.val, h i.property⟩
  apply (ENNReal.ofReal_le_ofReal_iff (relativeApprox_nonneg (hs t))).mp
  rw [relativeApprox_eq (hs s), relativeApprox_eq (hs t)]
  exact relativeEntropy_compress (compression_pos ρ.density.2.1 t)
    (compression_pos σ.density.2.1 t) f (fun _ _ h => Subtype.ext (congrArg (fun i : t => i.val) h))

private theorem entropyApprox_continuous (s : Finset I) : Continuous (entropyApprox s : State I → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro ρ
  have hd (τ : State I) : (compress s τ.coefficients).PosSemidef := compression_pos τ.density.2.1 s
  have hc : Continuous (fun τ : State I => compress s τ.coefficients) :=
    (compress_continuous s).comp coeff_continuous
  have ht := finiteEntropy_tendsto (.of_forall hd) (hc.continuousAt (x := ρ))
  have he (τ : State I) : ENNReal.ofReal (entropyApprox s τ) =
      QAlgorithms.Papers.Independent.Frontier18.P01.finiteEntropy (compress s τ.coefficients) :=
    (entropyApprox_eq s τ).trans (finiteEntropy_eq (hd τ))
  have hreal (τ : State I) :
      (QAlgorithms.Papers.Independent.Frontier18.P01.finiteEntropy (compress s τ.coefficients)).toReal =
        entropyApprox s τ := by rw [← he, ENNReal.toReal_ofReal (entropyApprox_nonneg s τ)]
  have hfin : QAlgorithms.Papers.Independent.Frontier18.P01.finiteEntropy
      (compress s ρ.coefficients) ≠ ⊤ := by rw [← he]; exact ENNReal.ofReal_ne_top
  change Tendsto (entropyApprox s) (𝓝 ρ) (𝓝 (entropyApprox s ρ))
  simpa only [Function.comp_def, hreal] using (ENNReal.tendsto_toReal hfin).comp ht

private def traceTerm (σ : State I) (s : Finset I) (ρ : State I) : ℝ :=
  let a := mass s ρ.coefficients
  a * Real.log a + mass s σ.coefficients - a

private theorem entropy_add_relative (σ ρ : State I) (s : Finset I) :
    entropyApprox s ρ + relativeApprox σ s ρ = energyLinear σ s ρ.coefficients + traceTerm σ s ρ := by
  simp only [entropyApprox, relativeApprox, entropyRaw, relativeRaw, energyLinear_apply, traceTerm,
    Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re, trace_compress]
  ring

private theorem traceTerm_continuous (σ : State I) (s : Finset I) : Continuous (traceTerm σ s) := by
  have hc : Continuous (fun ρ : State I => mass s ρ.coefficients) := by
    simpa only [Function.comp_def, massLinear_apply] using (massLinear_continuous s).comp coeff_continuous
  exact (((Real.continuous_mul_log.comp hc).add continuous_const).sub hc)

private theorem relativeApprox_continuous (σ : State I) (s : Finset I) : Continuous (relativeApprox σ s) := by
  have he : relativeApprox σ s =
      (fun ρ => energyLinear σ s ρ.coefficients + traceTerm σ s ρ - entropyApprox s ρ) := by
    funext ρ
    linarith [entropy_add_relative σ ρ s]
  rw [he]
  exact (((energyLinear_continuous σ s).comp coeff_continuous).add (traceTerm_continuous σ s)).sub
    (entropyApprox_continuous s)

private theorem entropyApprox_tendsto (ρ : State I) : Tendsto
    (fun s => ENNReal.ofReal (entropyApprox s ρ)) atTop (𝓝 (stateEntropyNats ρ)) :=
  tendsto_atTop_iSup fun _ _ h => ENNReal.ofReal_le_ofReal (entropyApprox_mono ρ h)

private theorem relativeApprox_tendsto (σ ρ : State I)
    (hs : ∀ s : Finset I, IsSupported (compress s ρ.coefficients) (compress s σ.coefficients)) : Tendsto
    (fun s => ENNReal.ofReal (relativeApprox σ s ρ)) atTop (𝓝 (stateRelativeEntropyNats ρ σ)) := by
  have he : stateRelativeEntropyNats ρ σ = ⨆ s : Finset I, ENNReal.ofReal (relativeApprox σ s ρ) := by
    unfold stateRelativeEntropyNats extendedRelativeEntropyNats
    congr with s
    exact (relativeApprox_eq (hs s)).symm
  rw [he]
  exact tendsto_atTop_iSup fun _ _ h => ENNReal.ofReal_le_ofReal (relativeApprox_mono σ ρ hs h)

end Hull
section UniformApproximation

attribute [local instance] Classical.decEq

variable {I : Type}

private theorem mass_hull_uniform {A : Set (State I)}
    (hA : ∀ ε : ℝ, 0 < ε → ∃ s : Finset I, ∀ ρ ∈ A, 1 - ε ≤ mass s ρ.coefficients) :
    TendstoUniformlyOn (fun (s : Finset I) (ρ : State I) => mass s ρ.coefficients) (fun _ => 1)
      atTop (stateClosedConvexHull A) := by
  classical
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨s, hs⟩ := hA (ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop s] with t ht ρ hρ
  have hco : ρ.coefficients ∈ (massLinear s) ⁻¹' Set.Ici (1 - ε / 2) :=
    closed_convex_bound hρ (isClosed_Ici.preimage (massLinear_continuous s))
      ((convex_Ici _).linear_preimage (massLinear s))
      (fun τ hτ => by simpa only [Set.mem_preimage, Set.mem_Ici, massLinear_apply] using hs τ hτ)
  have hl : 1 - ε / 2 ≤ mass s ρ.coefficients := by
    simpa only [Set.mem_preimage, Set.mem_Ici, massLinear_apply] using hco
  have hu := mass_le_one ρ t
  have hst := mass_mono_state ρ ht
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu)]
  linarith

private theorem traceTerm_uniform (σ : State I) {B : Set (State I)}
    (hmass : TendstoUniformlyOn (fun (s : Finset I) (ρ : State I) => mass s ρ.coefficients)
      (fun _ => 1) atTop B) :
    TendstoUniformlyOn (traceTerm σ) (fun _ => 0) atTop B := by
  let g : ℝ → ℝ := fun x => x * Real.log x
  have hg : Continuous g := Real.continuous_mul_log
  have hlog : TendstoUniformlyOn (fun (s : Finset I) (ρ : State I) => g (mass s ρ.coefficients))
      (fun _ => 0) atTop B := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 1)) ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hmass δ hδ] with s hs ρ hρ
    have ht : dist (mass s ρ.coefficients) 1 < δ := by
      rw [dist_comm]
      exact hs ρ hρ
    have h := hgδ ht
    simpa only [g, Real.log_one, mul_zero, dist_comm (0 : ℝ)] using h
  have hσ : TendstoUniformlyOn (fun (s : Finset I) (_ : State I) => mass s σ.coefficients)
      (fun _ => 1) atTop B := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp (mass_tendsto σ) ε hε] with s hs ρ hρ
    simpa only [dist_comm] using hs
  have h := (hlog.add hσ).sub hmass
  change TendstoUniformlyOn (traceTerm σ) (fun _ : State I => (0 : ℝ) + 1 - 1) atTop B at h
  simpa only [zero_add, sub_self] using h

private theorem linear_uniformCauchy_hull (A : Set (State I))
    (F : Finset I → Matrix I I ℂ →ₗ[ℝ] ℝ) (hF : ∀ s, Continuous (F s))
    (hA : UniformCauchySeqOn (fun s (ρ : State I) => F s ρ.coefficients) atTop A) :
    UniformCauchySeqOn (fun s (ρ : State I) => F s ρ.coefficients) atTop (stateClosedConvexHull A) := by
  classical
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
  obtain ⟨u, hu⟩ := Metric.uniformCauchySeqOn_iff.mp hA (ε / 2) (by positivity)
  refine ⟨u, fun s hs t ht ρ hρ => ?_⟩
  let L := F s - F t
  have hL : Continuous L := (hF s).sub (hF t)
  let C := L ⁻¹' Set.Icc (-(ε / 2)) (ε / 2)
  have hC : IsClosed C := isClosed_Icc.preimage hL
  have hv : Convex ℝ C := (convex_Icc _ _).linear_preimage L
  have hρ' := closed_convex_bound hρ hC hv (fun τ hτ => by
    change L τ.coefficients ∈ Set.Icc _ _
    apply abs_le.mp
    simpa only [L, LinearMap.sub_apply, ← Real.dist_eq] using (hu s hs t ht τ hτ).le)
  change L ρ.coefficients ∈ Set.Icc _ _ at hρ'
  rw [Real.dist_eq]
  exact (abs_le.mpr hρ').trans_lt (by linarith)

private theorem summand_uniformCauchy {B : Set (State I)} {F G : Finset I → State I → ℝ}
    (hF : ∀ ρ ∈ B, Monotone (F · ρ)) (hG : ∀ ρ ∈ B, Monotone (G · ρ))
    (h : UniformCauchySeqOn (fun s ρ => F s ρ + G s ρ) atTop B) : UniformCauchySeqOn F atTop B := by
  classical
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
  obtain ⟨u, hu⟩ := Metric.uniformCauchySeqOn_iff.mp h ε hε
  refine ⟨u, fun s hs t ht ρ hρ => ?_⟩
  let v := s ∪ t
  have hsv : s ≤ v := Finset.subset_union_left
  have htv : t ≤ v := Finset.subset_union_right
  have hFsv := hF ρ hρ hsv
  have hFtv := hF ρ hρ htv
  have hGsv := hG ρ hρ hsv
  have hGtv := hG ρ hρ htv
  have hvs := hu v (hs.trans hsv) s hs ρ hρ
  have hvt := hu v (ht.trans htv) t ht ρ hρ
  rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hvs hvt
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private theorem entropy_of_approx_uniformCauchy {B : Set (State I)}
    (h : UniformCauchySeqOn (entropyApprox (I := I)) atTop B) : FiniteContinuousOn stateEntropyNats B := by
  have hpoint (ρ : State I) (hρ : ρ ∈ B) :
      Tendsto (entropyApprox · ρ) atTop (𝓝 (stateEntropyNats ρ).toReal) ∧ stateEntropyNats ρ < ⊤ := by
    have hc : CauchySeq (entropyApprox · ρ) := by
      refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
      obtain ⟨u, hu⟩ := Metric.uniformCauchySeqOn_iff.mp h ε hε
      exact ⟨u, fun s hs t ht => hu s hs t ht ρ hρ⟩
    obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete hc
    have hr0 : 0 ≤ r := ge_of_tendsto hr (Eventually.of_forall (fun s => entropyApprox_nonneg s ρ))
    have he := tendsto_nhds_unique (entropyApprox_tendsto ρ) (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr)
    rw [he, ENNReal.toReal_ofReal hr0]
    exact ⟨hr, ENNReal.ofReal_lt_top⟩
  have hu := h.tendstoUniformlyOn_of_tendsto (fun ρ hρ => (hpoint ρ hρ).1)
  have hc := hu.continuousOn (Eventually.of_forall (fun s => (entropyApprox_continuous s).continuousOn)).frequently
  refine ⟨fun ρ hρ => (hpoint ρ hρ).2, ?_⟩
  refine (ENNReal.continuous_ofReal.comp_continuousOn hc).congr ?_
  exact fun ρ hρ => (ENNReal.ofReal_toReal (hpoint ρ hρ).2.ne).symm

/-- The two compression limits are uniform on the compact generating set. Their sum differs
from a linear functional by a uniformly vanishing trace correction. -/
theorem entropy_on_closed_hull (A : Set (State I)) (hclosed : IsClosed A)
    (hH : FiniteContinuousOn stateEntropyNats A) (σ : State I)
    (hD : FiniteContinuousOn (fun ρ => stateRelativeEntropyNats ρ σ) A)
    (hDbd : (⨆ ρ : A, stateRelativeEntropyNats ρ.val σ) < ⊤) :
    FiniteContinuousOn stateEntropyNats (stateClosedConvexHull A) := by
  classical
  let B := stateClosedConvexHull A
  have htight := tight_of_relative_bound A σ _ hDbd (fun ρ hρ => le_iSup (fun τ : A => stateRelativeEntropyNats τ.val σ) ⟨ρ, hρ⟩)
  have hcompact := isCompact_closure_of_tight A htight
  rw [hclosed.closure_eq] at hcompact
  have hsupport := allSupported_of_finite σ A hD.1
  have hsupB := allSupported_hull σ A hsupport
  have hHin : ContinuousOn (fun ρ => (stateEntropyNats ρ).toReal) A :=
    ENNReal.continuousOn_toReal.comp hH.2 (fun ρ hρ => (hH.1 ρ hρ).ne)
  have hDin : ContinuousOn (fun ρ => (stateRelativeEntropyNats ρ σ).toReal) A :=
    ENNReal.continuousOn_toReal.comp hD.2 (fun ρ hρ => (hD.1 ρ hρ).ne)
  have hHU := Monotone.tendstoUniformlyOn_of_forall_tendsto
    (F := entropyApprox) hcompact (fun s => (entropyApprox_continuous s).continuousOn)
    (fun ρ _ => entropyApprox_mono ρ) hHin (fun ρ hρ => by
      have he (s : Finset I) : (ENNReal.ofReal (entropyApprox s ρ)).toReal = entropyApprox s ρ :=
        ENNReal.toReal_ofReal (entropyApprox_nonneg s ρ)
      simpa only [Function.comp_def, he] using
        (ENNReal.tendsto_toReal (hH.1 ρ hρ).ne).comp (entropyApprox_tendsto ρ))
  have hDU := Monotone.tendstoUniformlyOn_of_forall_tendsto
    (F := relativeApprox σ) hcompact (fun s => (relativeApprox_continuous σ s).continuousOn)
    (fun ρ hρ => relativeApprox_mono σ ρ (hsupport ρ hρ)) hDin (fun ρ hρ => by
      have he (s : Finset I) : (ENNReal.ofReal (relativeApprox σ s ρ)).toReal = relativeApprox σ s ρ :=
        ENNReal.toReal_ofReal (relativeApprox_nonneg (hsupport ρ hρ s))
      simpa only [Function.comp_def, he] using
        (ENNReal.tendsto_toReal (hD.1 ρ hρ).ne).comp (relativeApprox_tendsto σ ρ (hsupport ρ hρ)))
  have hTB := traceTerm_uniform σ (mass_hull_uniform htight)
  have hAB : A ⊆ B := by
    intro ρ hρ ε hε
    exact ⟨ρ.coefficients, subset_convexHull ℝ _ ⟨ρ, hρ, rfl⟩, by
      simpa [traceSize_zero] using ENNReal.ofReal_pos.mpr hε⟩
  have he (s : Finset I) (ρ : State I) :
      entropyApprox s ρ + relativeApprox σ s ρ - traceTerm σ s ρ = energyLinear σ s ρ.coefficients := by
    linarith [entropy_add_relative σ ρ s]
  have hEA : UniformCauchySeqOn (fun s ρ => energyLinear σ s ρ.coefficients) atTop A := by
    have h := ((hHU.add hDU).sub (hTB.mono hAB)).uniformCauchySeqOn
    change UniformCauchySeqOn (fun s ρ => entropyApprox s ρ + relativeApprox σ s ρ - traceTerm σ s ρ)
      atTop A at h
    simpa only [he] using h
  have hEB := linear_uniformCauchy_hull A (energyLinear σ) (energyLinear_continuous σ) hEA
  have hh : UniformCauchySeqOn (fun s ρ => entropyApprox s ρ + relativeApprox σ s ρ) atTop B := by
    have h := hEB.add hTB.uniformCauchySeqOn
    change UniformCauchySeqOn (fun s ρ => energyLinear σ s ρ.coefficients + traceTerm σ s ρ) atTop B at h
    simpa only [entropy_add_relative] using h
  exact entropy_of_approx_uniformCauchy <|
    summand_uniformCauchy (fun ρ _ => entropyApprox_mono ρ)
      (fun ρ hρ => relativeApprox_mono σ ρ (hsupB ρ hρ)) hh

end UniformApproximation
end EntropyClosedHull

open QAlgorithms.Papers.Independent.Gap48.P18

theorem solution {I : Type} [Countable I] [Nonempty I]
    (A : Set (State I)) (hclosed : IsClosed A)
    (hentropy : FiniteContinuousOn stateEntropyNats A)
    (href : ∃ sigma : State I,
      FiniteContinuousOn (fun rho => stateRelativeEntropyNats rho sigma) A ∧
        (⨆ rho : A, stateRelativeEntropyNats rho.val sigma) < ⊤) :
    FiniteContinuousOn stateEntropyNats (stateClosedConvexHull A) := by
  obtain ⟨σ, hσ, hbound⟩ := href
  exact EntropyClosedHull.entropy_on_closed_hull A hclosed hentropy σ hσ hbound

end
