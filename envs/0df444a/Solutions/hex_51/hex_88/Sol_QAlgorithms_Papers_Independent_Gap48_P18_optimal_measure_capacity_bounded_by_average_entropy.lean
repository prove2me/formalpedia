-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P18.optimal_measure_capacity_bounded_by_average_entropy
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T03:18:59.38066+00:00
-- url     : https://prove2.me/submissions/ed3845c9-c2d6-4830-b845-b0f121cb8ca0

import Definitions.hex_7a.hex_57.Def_QAlgorithms_Papers_Independent_Gap48_P18
import Theorems.hex_61.hex_5e.Thm_QAlgorithms_Papers_Independent_Gap48_P18_invariant_information_radius
import Theorems.hex_34.hex_f6.Thm_QAlgorithms_Papers_Independent_Support50_P17_relativeEntropy_sum_le

/-!
# The capacity bound for an optimal measure

The finite-dimensional compression and spectral arguments use the calculations from
`entropy_continuous_closed_hull` and `invariant_information_radius`. We apply them to
coefficient integrals of probability measures and pass to the supremum of the compressions.
-/

noncomputable section

open Filter Matrix MeasureTheory
open scoped Matrix ComplexOrder ENNReal Topology ComplexConjugate Matrix.Norms.L2Operator
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (State IsDensity NuclearExpansion traceSize)
open QAlgorithms.Papers.Independent.Frontier18.P07
  (GeneralizedEnsemble finiteEntropy finiteRelativeEntropy extendedEntropyNats extendedRelativeEntropyNats)
open QAlgorithms.Papers.Independent.Gap48.P18
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy IsSupported)
open QAlgorithms.Papers.Independent.Support50.P17 (relativeEntropy_sum_le)

namespace OptimalMeasureEntropy

attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 1000000
set_option maxRecDepth 600

/-! ## Positive coefficient arrays -/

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
private theorem entry_le_traceSize {I : Type} (X : Matrix I I ℂ) (i j : I) :
    ENNReal.ofReal ‖X i j‖ ≤ traceSize X := by
  apply le_iInf
  intro e
  rw [e.coefficients i j]
  apply ENNReal.ofReal_le_ofReal
  have h := nuclear_coeff_norm_summable e i j
  exact (norm_tsum_le_tsum_norm h).trans
    (h.tsum_le_tsum (fun _ => norm_pair_le _ _ _ _) e.summable)
private theorem traceSize_zero {I : Type} : traceSize (0 : Matrix I I ℂ) = 0 := by
  let e : NuclearExpansion (0 : Matrix I I ℂ) := ⟨fun _ => 0, fun _ => 0, by simp, fun _ _ => by simp⟩
  exact bot_unique (by simpa [traceSize, e] using (iInf_le
    (fun f : NuclearExpansion (0 : Matrix I I ℂ) => ENNReal.ofReal (∑' n, ‖f.left n‖ * ‖f.right n‖)) e))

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

/-! ## Finite matrix calculations -/

namespace FiniteContinuity

open QAlgorithms.Papers.Independent.Frontier18.P07 (finiteRelativeEntropy)

variable {F : Type} [Fintype F] [DecidableEq F]

/-- Coefficients of `A` in the eigenbasis of `B`. -/
private def W (A B : Matrix F F ℂ) (hB : B.IsHermitian) : Matrix F F ℂ :=
  star (hB.eigenvectorUnitary : Matrix F F ℂ) * A * (hB.eigenvectorUnitary : Matrix F F ℂ)

private lemma tr_mul_cfc (A B : Matrix F F ℂ) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    (A * cfc f B).trace = ∑ k, W A B hB k k * (f (hB.eigenvalues k) : ℂ) := by
  rw [hB.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [show A * ((hB.eigenvectorUnitary : Matrix F F ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ f ∘ hB.eigenvalues) * star (hB.eigenvectorUnitary : Matrix F F ℂ))
      = (A * (hB.eigenvectorUnitary : Matrix F F ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ f ∘ hB.eigenvalues)) * star (hB.eigenvectorUnitary : Matrix F F ℂ)
      by simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, W, Function.comp_apply]
  rfl

private lemma re_tr_mul_cfc (A B : Matrix F F ℂ) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    (A * cfc f B).trace.re = ∑ k, (W A B hB k k).re * f (hB.eigenvalues k) := by
  rw [tr_mul_cfc A B hB f, Complex.re_sum]
  simp [Complex.mul_re]

private lemma W_diag_nonneg (A B : Matrix F F ℂ) (hA : A.PosSemidef) (hB : B.IsHermitian) (k : F) :
    0 ≤ W A B hB k k := by
  have h := hA.conjTranspose_mul_mul_same (hB.eigenvectorUnitary : Matrix F F ℂ)
  have := h.diag_nonneg (i := k)
  simpa [W, Matrix.star_eq_conjTranspose] using this

private lemma W_re_nonneg (A B : Matrix F F ℂ) (hA : A.PosSemidef) (hB : B.IsHermitian) (k : F) :
    0 ≤ (W A B hB k k).re :=
  (Complex.nonneg_iff.mp (W_diag_nonneg A B hA hB k)).1

private lemma W_eq_re (A B : Matrix F F ℂ) (hA : A.PosSemidef) (hB : B.IsHermitian) (k : F) :
    W A B hB k k = ((W A B hB k k).re : ℂ) := by
  have h := Complex.nonneg_iff.mp (W_diag_nonneg A B hA hB k)
  apply Complex.ext <;> simp [h.2]

private lemma W_as_dot (A B : Matrix F F ℂ) (hB : B.IsHermitian) (k : F) :
    W A B hB k k = star (fun j => (hB.eigenvectorUnitary : Matrix F F ℂ) j k) ⬝ᵥ
      (A *ᵥ fun j => (hB.eigenvectorUnitary : Matrix F F ℂ) j k) := by
  simp only [W, Matrix.mul_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul,
    Finset.mul_sum, Matrix.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma Ustar_B_U (B : Matrix F F ℂ) (hB : B.IsHermitian) :
    star (hB.eigenvectorUnitary : Matrix F F ℂ) * B * (hB.eigenvectorUnitary : Matrix F F ℂ) =
      Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
  have := hB.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at this
  simpa using this

private lemma U_mul_star (B : Matrix F F ℂ) (hB : B.IsHermitian) :
    (hB.eigenvectorUnitary : Matrix F F ℂ) * star (hB.eigenvectorUnitary : Matrix F F ℂ) = 1 :=
  Unitary.mul_star_self_of_mem hB.eigenvectorUnitary.2

private lemma B_mul_U (B : Matrix F F ℂ) (hB : B.IsHermitian) :
    B * (hB.eigenvectorUnitary : Matrix F F ℂ) =
      (hB.eigenvectorUnitary : Matrix F F ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
  rw [← Ustar_B_U B hB]
  calc B * (hB.eigenvectorUnitary : Matrix F F ℂ)
      = ((hB.eigenvectorUnitary : Matrix F F ℂ) * star (hB.eigenvectorUnitary : Matrix F F ℂ)) * B *
          (hB.eigenvectorUnitary : Matrix F F ℂ) := by rw [U_mul_star, Matrix.one_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

private lemma ker_iff (A B : Matrix F F ℂ) (hA : A.PosSemidef) (hB : B.IsHermitian) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin ↔
      ∀ k, hB.eigenvalues k = 0 → W A B hB k k = 0 := by
  set U : Matrix F F ℂ := (hB.eigenvectorUnitary : Matrix F F ℂ) with hU
  constructor
  · intro h k hk
    have hv : B *ᵥ (fun j => U j k) = 0 := by
      funext j
      have := congrFun (congrFun (B_mul_U B hB) j) k
      rw [Matrix.mul_diagonal] at this
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hU, hk] using this
    have hAv : A *ᵥ (fun j => U j k) = 0 := by
      have := h (show (fun j => U j k) ∈ LinearMap.ker B.mulVecLin by simpa using hv)
      simpa using this
    rw [W_as_dot, ← hU, hAv, dotProduct_zero]
  · intro h x hx
    have hx' : B *ᵥ x = 0 := by simpa using hx
    set w := star U *ᵥ x with hw
    have hxw : x = U *ᵥ w := by
      rw [hw, Matrix.mulVec_mulVec, hU, U_mul_star, Matrix.one_mulVec]
    have hbw : ∀ k, hB.eigenvalues k ≠ 0 → w k = 0 := by
      intro k hk
      have h0 : (star U * B * U) *ᵥ w = 0 := by
        rw [← Matrix.mulVec_mulVec, ← hxw, ← Matrix.mulVec_mulVec, hx', Matrix.mulVec_zero]
      rw [hU, Ustar_B_U] at h0
      have := congrFun h0 k
      rw [Matrix.mulVec_diagonal] at this
      simp only [Function.comp_apply, Pi.zero_apply, mul_eq_zero] at this
      rcases this with h1 | h1
      · exact absurd (by simpa using h1) hk
      · exact h1
    have hAk : ∀ k, hB.eigenvalues k = 0 → A *ᵥ (fun j => U j k) = 0 := by
      intro k hk
      rw [← Matrix.PosSemidef.dotProduct_mulVec_zero_iff hA]
      rw [← W_as_dot]
      exact h k hk
    show A *ᵥ x = 0
    rw [hxw, Matrix.mulVec_mulVec]
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : hB.eigenvalues k = 0
    · have := congrFun (hAk k hk) i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [Matrix.mul_apply, this, zero_mul]
    · rw [hbw k hk, mul_zero]

/-- The `ε`-regularised Lindblad expression. -/
private def gε (A B : Matrix F F ℂ) (ε : ℝ) : ℝ :=
  (A * cfc Real.log A).trace.re - (A * cfc (fun x => Real.log (x + ε)) B).trace.re +
    B.trace.re - A.trace.re

private lemma fre_val (A B : Matrix F F ℂ) :
    (A * cfc Real.log A - A * cfc Real.log B + B - A).trace.re =
      (A * cfc Real.log A).trace.re - (A * cfc Real.log B).trace.re + B.trace.re - A.trace.re := by
  simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re]

/-- Lindblad's finite relative entropy is the increasing limit of its `ε`-regularisations. -/
private theorem fre_iSup (A B : Matrix F F ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    finiteRelativeEntropy A B = ⨆ n : ℕ, ENNReal.ofReal (gε A B (1 / ((n:ℝ) + 1))) := by
  have hH := hB.isHermitian
  have hg : ∀ ε, gε A B ε = ((A * cfc Real.log A).trace.re + B.trace.re - A.trace.re) -
      ∑ k, (W A B hH k k).re * Real.log (hH.eigenvalues k + ε) := by
    intro ε; rw [gε, re_tr_mul_cfc A B hH]; ring
  have hc0 : ∀ k, 0 ≤ (W A B hH k k).re := fun k => W_re_nonneg A B hA hH k
  have hb0 : ∀ k, 0 ≤ hH.eigenvalues k := fun k => hB.eigenvalues_nonneg k
  have hεpos : ∀ n : ℕ, 0 < 1 / ((n:ℝ) + 1) := fun n => by positivity
  have hmono : Monotone (fun n : ℕ => ENNReal.ofReal (gε A B (1 / ((n:ℝ) + 1)))) := by
    refine monotone_nat_of_le_succ fun n => ENNReal.ofReal_le_ofReal ?_
    rw [hg, hg]
    have : ∑ k, (W A B hH k k).re * Real.log (hH.eigenvalues k + 1 / (((n+1:ℕ):ℝ) + 1)) ≤
        ∑ k, (W A B hH k k).re * Real.log (hH.eigenvalues k + 1 / ((n:ℝ) + 1)) := by
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hc0 k)
      have h1 : 1 / (((n+1:ℕ):ℝ) + 1) ≤ 1 / ((n:ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity); push_cast; linarith
      exact Real.log_le_log (by have := hεpos (n+1); linarith [hb0 k]) (by linarith)
    linarith
  have hε0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  unfold finiteRelativeEntropy
  split_ifs with hker
  · have hz := (ker_iff A B hA hH).mp hker
    have hcz : ∀ k, hH.eigenvalues k = 0 → (W A B hH k k).re = 0 := fun k hk => by simp [hz k hk]
    have hval : (A * cfc Real.log A - A * cfc Real.log B + B - A).trace.re =
        ((A * cfc Real.log A).trace.re + B.trace.re - A.trace.re) -
          ∑ k, (W A B hH k k).re * Real.log (hH.eigenvalues k) := by
      rw [fre_val, re_tr_mul_cfc A B hH]; ring
    have hlim : Tendsto (fun n : ℕ => gε A B (1 / ((n:ℝ) + 1))) atTop
        (𝓝 (((A * cfc Real.log A).trace.re + B.trace.re - A.trace.re) -
          ∑ k, (W A B hH k k).re * Real.log (hH.eigenvalues k))) := by
      simp_rw [hg]
      refine tendsto_const_nhds.sub (tendsto_finsetSum _ fun k _ => ?_)
      by_cases hk : hH.eigenvalues k = 0
      · simp [hcz k hk]
      · refine Tendsto.const_mul _ ?_
        have hpos : 0 < hH.eigenvalues k := lt_of_le_of_ne (hb0 k) (Ne.symm hk)
        have h2 : Tendsto (fun n : ℕ => hH.eigenvalues k + 1 / ((n:ℝ) + 1)) atTop
            (𝓝 (hH.eigenvalues k)) := by
          simpa using (tendsto_const_nhds (x := hH.eigenvalues k)).add hε0
        exact ((Real.continuousAt_log hpos.ne').tendsto).comp h2
    rw [hval]
    exact (tendsto_nhds_unique (tendsto_atTop_iSup hmono) (ENNReal.tendsto_ofReal hlim)).symm
  · have hz : ¬ ∀ k, hH.eigenvalues k = 0 → W A B hH k k = 0 :=
      fun h => hker ((ker_iff A B hA hH).mpr h)
    push Not at hz
    obtain ⟨k0, hk0, hW⟩ := hz
    have hc0pos : 0 < (W A B hH k0 k0).re := by
      rcases (hc0 k0).lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [W_eq_re A B hA hH k0, ← h]; simp) hW
    symm
    rw [iSup_eq_top]
    intro r hr
    have hlow : ∀ n : ℕ, ((A * cfc Real.log A).trace.re + B.trace.re - A.trace.re) -
        (∑ k ∈ Finset.univ.erase k0, (W A B hH k k).re * Real.log (hH.eigenvalues k + 1)) +
        (W A B hH k0 k0).re * Real.log ((n:ℝ) + 1) ≤ gε A B (1 / ((n:ℝ) + 1)) := by
      intro n
      rw [hg, ← Finset.add_sum_erase _ _ (Finset.mem_univ k0), hk0, zero_add, one_div, Real.log_inv]
      have : ∑ k ∈ Finset.univ.erase k0, (W A B hH k k).re * Real.log (hH.eigenvalues k + ((n:ℝ) + 1)⁻¹)
          ≤ ∑ k ∈ Finset.univ.erase k0, (W A B hH k k).re * Real.log (hH.eigenvalues k + 1) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hc0 k)
        have h1 : ((n:ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
        have h2 : 0 < ((n:ℝ) + 1)⁻¹ := by positivity
        exact Real.log_le_log (by linarith [hb0 k]) (by linarith)
      linarith
    have htend : Tendsto (fun n : ℕ => ((A * cfc Real.log A).trace.re + B.trace.re - A.trace.re) -
        (∑ k ∈ Finset.univ.erase k0, (W A B hH k k).re * Real.log (hH.eigenvalues k + 1)) +
        (W A B hH k0 k0).re * Real.log ((n:ℝ) + 1)) atTop atTop := by
      refine tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atTop hc0pos ?_)
      exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop r.toReal).exists
    refine ⟨n, ?_⟩
    calc r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hr.ne).symm
      _ < ENNReal.ofReal (gε A B (1 / ((n:ℝ) + 1))) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr (by linarith [hlow n])

/-! ## Continuity of the regularised expression and lower semicontinuity -/

private lemma spec_nonneg (M : Matrix F F ℂ) (hM : M.PosSemidef) : spectrum ℝ M ⊆ Set.Ici 0 := by
  intro x hx
  rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨k, rfl⟩ := hx
  exact hM.eigenvalues_nonneg k

open scoped Matrix.Norms.L2Operator in
private lemma cfc_contOn_psd (f : ℝ → ℝ) (s : Set ℝ) (hs : IsOpen s) (hsub : Set.Ici (0:ℝ) ⊆ s)
    (hf : ContinuousOn f s) :
    ContinuousOn (fun M : Matrix F F ℂ => cfc f M) {M | M.PosSemidef} := by
  refine ContinuousOn.cfc_of_mem_nhdsSet (𝕜 := ℝ) (s := s) f (a := fun M => M) ?_ continuousOn_id
    (fun M hM => hM.isHermitian.isSelfAdjoint) hf
  refine hs.mem_nhdsSet.mpr (Set.iUnion₂_subset fun M hM => (spec_nonneg M hM).trans hsub)

private lemma tendsto_cfc_psd (f : ℝ → ℝ) (s : Set ℝ) (hs : IsOpen s) (hsub : Set.Ici (0:ℝ) ⊆ s)
    (hf : ContinuousOn f s) {a : ℕ → Matrix F F ℂ} {A : Matrix F F ℂ}
    (ha : ∀ n, (a n).PosSemidef) (hA : A.PosSemidef) (h : Tendsto a atTop (𝓝 A)) :
    Tendsto (fun n => cfc f (a n)) atTop (𝓝 (cfc f A)) := by
  have hc := (cfc_contOn_psd (F := F) f s hs hsub hf) A hA
  exact hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall ha⟩)

private lemma mul_cfc_log (A : Matrix F F ℂ) (hA : A.IsHermitian) :
    A * cfc Real.log A = cfc (fun x => x * Real.log x) A := by
  have hfin : (spectrum ℝ A).Finite := Matrix.finite_real_spectrum
  rw [cfc_mul (fun x => x) Real.log A (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_id' ℝ A hA.isSelfAdjoint]

omit [DecidableEq F] in
private lemma tr_re_tendsto {M : ℕ → Matrix F F ℂ} {M0 : Matrix F F ℂ} (h : Tendsto M atTop (𝓝 M0)) :
    Tendsto (fun n => (M n).trace.re) atTop (𝓝 M0.trace.re) :=
  ((Complex.continuous_re.comp (continuous_id.matrix_trace)).tendsto M0).comp h

private lemma gε_tendsto (ε : ℝ) (hε : 0 < ε) {a b : ℕ → Matrix F F ℂ} {A B : Matrix F F ℂ}
    (ha : ∀ n, (a n).PosSemidef) (hb : ∀ n, (b n).PosSemidef) (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hta : Tendsto a atTop (𝓝 A)) (htb : Tendsto b atTop (𝓝 B)) :
    Tendsto (fun n => gε (a n) (b n) ε) atTop (𝓝 (gε A B ε)) := by
  have h1 : Tendsto (fun n => cfc (fun x => x * Real.log x) (a n)) atTop
      (𝓝 (cfc (fun x => x * Real.log x) A)) :=
    tendsto_cfc_psd _ Set.univ isOpen_univ (Set.subset_univ _)
      (Real.continuous_mul_log.continuousOn) ha hA hta
  have h2 : Tendsto (fun n => cfc (fun x => Real.log (x + ε)) (b n)) atTop
      (𝓝 (cfc (fun x => Real.log (x + ε)) B)) := by
    refine tendsto_cfc_psd _ (Set.Ioi (-ε)) isOpen_Ioi
      (fun x hx => by simp only [Set.mem_Ici] at hx; simp only [Set.mem_Ioi]; linarith) ?_ hb hB htb
    refine ContinuousOn.log (by fun_prop) fun x hx => ?_
    simp only [Set.mem_Ioi] at hx; linarith
  have h3 := tr_re_tendsto (hta.mul h2)
  have h4 := tr_re_tendsto h1
  have h5 := tr_re_tendsto hta
  have h6 := tr_re_tendsto htb
  have e : ∀ n, gε (a n) (b n) ε = (cfc (fun x => x * Real.log x) (a n)).trace.re -
      (a n * cfc (fun x => Real.log (x + ε)) (b n)).trace.re + (b n).trace.re - (a n).trace.re :=
    fun n => by rw [gε, mul_cfc_log _ (ha n).isHermitian]
  rw [show gε A B ε = (cfc (fun x => x * Real.log x) A).trace.re -
      (A * cfc (fun x => Real.log (x + ε)) B).trace.re + B.trace.re - A.trace.re by
    rw [gε, mul_cfc_log _ hA.isHermitian]]
  simp_rw [e]
  exact ((h4.sub h3).add h6).sub h5

end FiniteContinuity

open FiniteContinuity

private lemma klein_sc (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    0 ≤ a * Real.log a - a * Real.log b + b - a := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp; linarith
  · have hb' : 0 < b := lt_of_le_of_ne hb (fun h0 => absurd (hab h0.symm) h.ne')
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos h hb')
    rw [Real.log_div h.ne' hb'.ne', inv_div] at h1
    have h2 : a * (1 - b / a) ≤ a * (Real.log a - Real.log b) := mul_le_mul_of_nonneg_left h1 ha
    have e : a * (1 - b / a) = a - b := by field_simp
    nlinarith
private theorem radius_col_normSq {F : Type} [Fintype F] [DecidableEq F] {U : Matrix F F ℂ} (hU : U ∈ unitary (Matrix F F ℂ)) (j : F) :
    ∑ i, Complex.normSq (U i j) = 1 := by
  have h := congrArg (fun M : Matrix F F ℂ => (M j j).re) (Unitary.mem_iff.mp hU).1
  simpa [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, mul_comm, Complex.mul_conj] using h

private theorem radius_row_normSq {F : Type} [Fintype F] [DecidableEq F] {U : Matrix F F ℂ} (hU : U ∈ unitary (Matrix F F ℂ)) (i : F) :
    ∑ j, Complex.normSq (U i j) = 1 := by
  have h := congrArg (fun M : Matrix F F ℂ => (M i i).re) (Unitary.mem_iff.mp hU).2
  simpa [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, Complex.mul_conj] using h

private def trD {F : Type} [Fintype F] [DecidableEq F] (X Y : Matrix F F ℂ) : ℝ :=
  (X * cfc Real.log X - X * cfc Real.log Y + Y - X).trace.re

private theorem trD_trace_lower {F : Type} [Fintype F] [DecidableEq F] {X Y : Matrix F F ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hK : LinearMap.ker Y.mulVecLin ≤ LinearMap.ker X.mulVecLin)
    (k : ℝ) (hk : 0 < k) : Real.log k * X.trace.re + (1 - k) * Y.trace.re ≤ trD X Y := by
  let U : Matrix F F ℂ := hX.isHermitian.eigenvectorUnitary
  have hXeq : X = U * diagonal (RCLike.ofReal ∘ hX.isHermitian.eigenvalues) * star U :=
    hX.isHermitian.spectral_theorem
  let w (i j : F) : ℝ := Complex.normSq
    ((star U * (hY.isHermitian.eigenvectorUnitary : Matrix F F ℂ)) i j)
  let x := hX.isHermitian.eigenvalues
  let y := hY.isHermitian.eigenvalues
  have hz : ∀ j, y j = 0 → W X Y hY.isHermitian j j = 0 :=
    (ker_iff X Y hX hY.isHermitian).mp hK
  let C := star U * (hY.isHermitian.eigenvectorUnitary : Matrix F F ℂ)
  have hC : C ∈ unitary (Matrix F F ℂ) := (unitary _).mul_mem
    (Unitary.star_mem hX.isHermitian.eigenvectorUnitary.2) hY.isHermitian.eigenvectorUnitary.2
  have hsumY (j : F) : ∑ i, w i j = 1 := radius_col_normSq hC j
  have hsumX (i : F) : ∑ j, w i j = 1 := radius_row_normSq hC i
  have hdiag j : (W X Y hY.isHermitian j j).re = ∑ i, x i * w i j := by
    let V : Matrix F F ℂ := hY.isHermitian.eigenvectorUnitary
    have he : W X Y hY.isHermitian = star C * diagonal (RCLike.ofReal ∘ x) * C := by
      unfold W
      change star V * X * V = _
      calc
        star V * X * V = star V * (U * diagonal (RCLike.ofReal ∘ x) * star U) * V := by
          rw [← hXeq]
        _ = _ := by simp only [C, V, star_mul, star_star, mul_assoc]
    rw [he, Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    change ((starRingEnd ℂ (C i j) * (x i : ℂ)) * C i j).re = _
    rw [mul_comm _ (x i : ℂ), mul_assoc, mul_comm _ (C i j), Complex.mul_conj,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsupp i j (hj : y j = 0) (hw : w i j ≠ 0) : x i = 0 := by
    have he := hdiag j
    rw [hz j hj, Complex.zero_re] at he
    have hnon (k : F) : 0 ≤ x k * w k j := mul_nonneg (hX.eigenvalues_nonneg k) (Complex.normSq_nonneg _)
    have h := Finset.single_le_sum (f := fun k => x k * w k j) (fun k _ => hnon k) (Finset.mem_univ i)
    rw [← he] at h
    exact (mul_eq_zero.mp (h.antisymm (hnon i))).resolve_right hw
  have hlogX : (X * cfc Real.log X).trace.re = ∑ i, x i * Real.log (x i) := by
    rw [FiniteContinuity.re_tr_mul_cfc X X hX.isHermitian, W, FiniteContinuity.Ustar_B_U X hX.isHermitian]
    simp [x, Function.comp_def]
  have htraceX : X.trace.re = ∑ i, x i := by
    simpa [Complex.re_sum, x, Function.comp_def] using congrArg Complex.re hX.isHermitian.trace_eq_sum_eigenvalues
  have htraceY : Y.trace.re = ∑ j, y j := by
    simpa [Complex.re_sum, y, Function.comp_def] using congrArg Complex.re hY.isHermitian.trace_eq_sum_eigenvalues
  have hterm (i j : F) : (Real.log k * x i + (1 - k) * y j) * w i j ≤
      (x i * Real.log (x i) - x i * Real.log (y j) + y j - x i) * w i j := by
    by_cases hw : w i j = 0
    · simp [hw]
    apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
    by_cases hj : y j = 0
    · simp [hj, hsupp i j hj hw]
    have h := klein_sc (x i) (k * y j) (hX.eigenvalues_nonneg i)
      (mul_nonneg hk.le (hY.eigenvalues_nonneg j)) (fun hh => False.elim ((mul_ne_zero hk.ne' hj) hh))
    rw [Real.log_mul hk.ne' hj] at h
    nlinarith only [h]
  have h := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => hterm i j
  have row (g : F → ℝ) : (∑ j, ∑ i, g i * w i j) = ∑ i, g i := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hsumX, mul_one]
  have col (g : F → ℝ) : (∑ j, ∑ i, g j * w i j) = ∑ j, g j := by
    simp_rw [← Finset.mul_sum, hsumY, mul_one]
  rw [trD, fre_val, hlogX, FiniteContinuity.re_tr_mul_cfc X Y hY.isHermitian, htraceX, htraceY]
  simp_rw [hdiag, Finset.sum_mul]
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h
  rw [row (fun i => Real.log k * x i), col (fun j => 1 * y j), col (fun j => k * y j),
    row (fun i => x i * Real.log (x i)), col y, row x] at h
  simp only [one_mul, ← Finset.mul_sum] at h
  rw [sub_mul, one_mul]
  simpa only [mul_right_comm] using h

private theorem trD_nonneg {F : Type} [Fintype F] [DecidableEq F] {X Y : Matrix F F ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hK : LinearMap.ker Y.mulVecLin ≤ LinearMap.ker X.mulVecLin) : 0 ≤ trD X Y := by
  simpa using trD_trace_lower hX hY hK 1 zero_lt_one
private theorem klein_strict {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : b = 0 → a = 0)
    (hne : a ≠ b) : 0 < a * Real.log a - a * Real.log b + b - a := by
  have hb' : 0 < b := lt_of_le_of_ne hb (fun h => hne ((h0 h.symm).trans h))
  rcases ha.eq_or_lt with h | ha
  · subst a
    simpa using hb'
  have hd : b / a ≠ 1 := by
    rw [ne_eq, div_eq_iff ha.ne', one_mul]
    exact hne.symm
  have hh := Real.log_lt_sub_one_of_pos (div_pos hb' ha) hd
  rw [Real.log_div hb'.ne' ha.ne'] at hh
  have ht := mul_lt_mul_of_pos_left hh ha
  rw [mul_sub a (b / a) 1, mul_comm a (b / a), div_mul_cancel₀ _ ha.ne', mul_one] at ht
  linarith

private theorem finiteD_eq_zero_imp {F : Type} [Fintype F] [DecidableEq F] {X Y : Matrix F F ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hzero : finiteRelativeEntropy X Y = 0) : X = Y := by
  have hK : LinearMap.ker Y.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
    by_contra h
    simp [finiteRelativeEntropy, h] at hzero
  have hD : trD X Y = 0 := by
    exact le_antisymm (ENNReal.ofReal_le_ofReal_iff (p := trD X Y) (q := 0) le_rfl |>.mp (by
      simpa [finiteRelativeEntropy, hK, trD] using hzero.le)) (trD_nonneg hX hY hK)
  let U : Matrix F F ℂ := hX.isHermitian.eigenvectorUnitary
  let V : Matrix F F ℂ := hY.isHermitian.eigenvectorUnitary
  let x := hX.isHermitian.eigenvalues
  let y := hY.isHermitian.eigenvalues
  let C := star U * V
  let w (i j : F) := Complex.normSq (C i j)
  have hU : U ∈ unitary (Matrix F F ℂ) := hX.isHermitian.eigenvectorUnitary.2
  have hV : V ∈ unitary (Matrix F F ℂ) := hY.isHermitian.eigenvectorUnitary.2
  have hC : C ∈ unitary (Matrix F F ℂ) := (unitary _).mul_mem (Unitary.star_mem hU) hV
  have eqX : X = U * diagonal (RCLike.ofReal ∘ x) * star U := hX.isHermitian.spectral_theorem
  have eqY : Y = V * diagonal (RCLike.ofReal ∘ y) * star V := hY.isHermitian.spectral_theorem
  have hrow i : ∑ j, w i j = 1 := radius_row_normSq hC i
  have hcol j : ∑ i, w i j = 1 := radius_col_normSq hC j
  have rotate : W X Y hY.isHermitian = star C * diagonal (RCLike.ofReal ∘ x) * C := by
    unfold W
    change star V * X * V = _
    calc
      star V * X * V = star V * (U * diagonal (RCLike.ofReal ∘ x) * star U) * V := by rw [← eqX]
      _ = _ := by simp only [C, star_mul, star_star, mul_assoc]
  have hdiag j : (W X Y hY.isHermitian j j).re = ∑ i, x i * w i j := by
    rw [rotate, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    change ((starRingEnd ℂ (C i j) * (x i : ℂ)) * C i j).re = _
    rw [mul_comm _ (x i : ℂ), mul_assoc, mul_comm _ (C i j), Complex.mul_conj,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hek i j (h : w i j ≠ 0) (hj : y j = 0) : x i = 0 := by
    have hz := (ker_iff X Y hX hY.isHermitian).mp hK j hj
    have hd := hdiag j
    rw [hz, Complex.zero_re] at hd
    have hn k : 0 ≤ x k * w k j := mul_nonneg (hX.eigenvalues_nonneg k) (Complex.normSq_nonneg _)
    have ht := Finset.single_le_sum (f := fun k => x k * w k j) (fun k _ => hn k) (Finset.mem_univ i)
    rw [← hd] at ht
    exact (mul_eq_zero.mp (ht.antisymm (hn i))).resolve_right h
  have trX : X.trace.re = ∑ i, x i := by
    simpa [Complex.re_sum, x, Function.comp_def] using congrArg Complex.re hX.isHermitian.trace_eq_sum_eigenvalues
  have trY : Y.trace.re = ∑ j, y j := by
    simpa [Complex.re_sum, y, Function.comp_def] using congrArg Complex.re hY.isHermitian.trace_eq_sum_eigenvalues
  have hlogX : (X * cfc Real.log X).trace.re = ∑ i, x i * Real.log (x i) := by
    rw [FiniteContinuity.re_tr_mul_cfc X X hX.isHermitian, W, FiniteContinuity.Ustar_B_U X hX.isHermitian]
    simp [x, Function.comp_def]
  let term (i j : F) := (x i * Real.log (x i) - x i * Real.log (y j) + y j - x i) * w i j
  have hterm (i j : F) : 0 ≤ term i j := by
    by_cases hw : w i j = 0
    · simp [term, hw]
    exact mul_nonneg (klein_sc _ _ (hX.eigenvalues_nonneg i) (hY.eigenvalues_nonneg j) (hek i j hw))
      (Complex.normSq_nonneg _)
  have row (g : F → ℝ) : (∑ j, ∑ i, g i * w i j) = ∑ i, g i := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrow, mul_one]
  have col (g : F → ℝ) : (∑ j, ∑ i, g j * w i j) = ∑ j, g j := by
    simp_rw [← Finset.mul_sum, hcol, mul_one]
  have hsum : (∑ j, ∑ i, term i j) = 0 := by
    rw [← hD, trD, fre_val, hlogX, FiniteContinuity.re_tr_mul_cfc X Y hY.isHermitian, trX, trY]
    simp only [term, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [row, col, row]
    simp_rw [hdiag, Finset.sum_mul]
    simp only [mul_right_comm, y]
  have hxy (i j : F) : x i = y j ∨ C i j = 0 := by
    by_cases hw : w i j = 0
    · exact Or.inr (Complex.normSq_eq_zero.mp hw)
    by_contra! h
    have hp := mul_pos (klein_strict (hX.eigenvalues_nonneg i) (hY.eigenvalues_nonneg j) (hek i j hw) h.1)
      ((Complex.normSq_nonneg _).lt_of_ne (Ne.symm hw))
    have hs₁ := Finset.single_le_sum (f := fun i => term i j) (fun i _ => hterm i j) (Finset.mem_univ i)
    have hs₂ := Finset.single_le_sum (f := fun j => ∑ i, term i j)
      (fun j _ => Finset.sum_nonneg fun i _ => hterm i j) (Finset.mem_univ j)
    exact (lt_irrefl (0 : ℝ)) ((hp.trans_le (hs₁.trans hs₂)).trans_eq hsum)
  have hcomm : diagonal (RCLike.ofReal ∘ x) * C = C * diagonal (RCLike.ofReal ∘ y) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases hxy i j with he | h0
    · simp [he, mul_comm]
    · simp [h0]
  have hUV : U * C = V := by
    rw [show C = star U * V from rfl, ← mul_assoc, (Unitary.mem_iff.mp hU).2, one_mul]
  have hVU : C * star V = star U := by
    rw [show C = star U * V from rfl, mul_assoc, (Unitary.mem_iff.mp hV).2, mul_one]
  calc
    X = U * diagonal (RCLike.ofReal ∘ x) * (C * star V) := by rw [hVU]; exact eqX
    _ = U * (diagonal (RCLike.ofReal ∘ x) * C) * star V := by simp only [mul_assoc]
    _ = Y := by rw [hcomm, ← mul_assoc U, hUV]; exact eqY.symm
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
end FiniteCalculus

private abbrev relativeRaw {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) : ℝ := trD A B

private theorem relativeRaw_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hs : IsSupported A B) : 0 ≤ relativeRaw A B := trD_nonneg hA hB hs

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
  unfold relativeRaw trD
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
      simp only [relativeRaw, trD, Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re,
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

/-! ## Finite compressions of a probability law -/

section Integration

variable {I : Type} (μ : Measure (State I)) [IsProbabilityMeasure μ]

private theorem coeff_integrable (i j : I) :
    Integrable (fun x : State I => x.coefficients i j) μ :=
  Integrable.of_bound (stateCoefficients_continuous i j).aestronglyMeasurable 1
    (Eventually.of_forall fun x => state_entry_le_one x i j)

private def signal (s : Finset I) (x : State I) : Matrix s s ℂ := compress s x.coefficients

private theorem signal_continuous (s : Finset I) : Continuous (signal s : State I → Matrix s s ℂ) :=
  continuous_pi fun i => continuous_pi fun j => stateCoefficients_continuous i.val j.val

private theorem signal_psd (s : Finset I) (x : State I) : (signal s x).PosSemidef :=
  compression_pos x.density.2.1 s

private def blockMean (s : Finset I) : Matrix s s ℂ := compress s (meanCoefficients μ)

private def coefficientBall (J : Type) : Set (Matrix J J ℂ) :=
  {X | ∀ i j, X i j ∈ Metric.closedBall 0 1}

private theorem compact_coefficientBall (J : Type) : IsCompact (coefficientBall J) := by
  change IsCompact {X : J → J → ℂ | ∀ i, X i ∈ {x : J → ℂ | ∀ j, x j ∈ Metric.closedBall 0 1}}
  exact isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _

private theorem state_mem_coefficientBall (x : State I) : x.coefficients ∈ coefficientBall I := by
  intro i j
  simpa [Metric.mem_closedBall, dist_zero_right] using state_entry_le_one x i j

private theorem signal_mem_coefficientBall (s : Finset I) (x : State I) :
    signal s x ∈ coefficientBall s :=
  fun i j => state_mem_coefficientBall x i.val j.val

private theorem signal_integrable (s : Finset I) : Integrable (signal s) μ := by
  obtain ⟨C, hC⟩ := (compact_coefficientBall s).isBounded.exists_norm_le
  exact Integrable.of_bound (signal_continuous s).aestronglyMeasurable C
    (Eventually.of_forall fun x => hC _ (signal_mem_coefficientBall s x))

private theorem integral_signal (s : Finset I) : (∫ x, signal s x ∂μ) = blockMean μ s := by
  ext i j
  let proj : Matrix s s ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun X => X i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change proj.toContinuousLinearMap (∫ x, signal s x ∂μ) = ∫ x : State I, proj (signal s x) ∂μ
  exact proj.toContinuousLinearMap.integral_comp_comm (signal_integrable μ s) |>.symm

private def traceMap {F : Type} [Fintype F] [DecidableEq F] : Matrix F F ℂ →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp (Matrix.traceLinearMap F ℝ ℂ)

private theorem integrate_map (s : Finset I) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (L : Matrix s s ℂ →ₗ[ℝ] E) :
    (∫ x, L (signal s x) ∂μ) = L (blockMean μ s) := by
  rw [← integral_signal μ s]
  exact L.toContinuousLinearMap.integral_comp_comm (signal_integrable μ s)

private theorem integrable_map (s : Finset I) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Matrix s s ℂ →ₗ[ℝ] E) :
    Integrable (fun x => L (signal s x)) μ :=
  L.toContinuousLinearMap.integrable_comp (signal_integrable μ s)

private def quadraticMap {F : Type} [Fintype F] [DecidableEq F] (v : F → ℂ) :
    Matrix F F ℂ →ₗ[ℝ] ℂ where
  toFun X := star v ⬝ᵥ (X *ᵥ v)
  map_add' X Y := by simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' a X := by simp [Matrix.smul_mulVec, dotProduct_smul]

private theorem blockMean_psd (s : Finset I) : (blockMean μ s).PosSemidef := by
  have hquad (v : s → ℂ) : 0 ≤ quadraticMap v (blockMean μ s) := by
    rw [← integrate_map μ s (quadraticMap v)]
    apply Complex.nonneg_iff.mpr
    change 0 ≤ Complex.reCLM (∫ x, quadraticMap v (signal s x) ∂μ) ∧
      0 = Complex.imCLM (∫ x, quadraticMap v (signal s x) ∂μ)
    rw [← Complex.reCLM.integral_comp_comm (integrable_map μ s (quadraticMap v)),
      ← Complex.imCLM.integral_comp_comm (integrable_map μ s (quadraticMap v))]
    constructor
    · exact integral_nonneg fun x => (Complex.nonneg_iff.mp ((signal_psd s x).dotProduct_mulVec_nonneg v)).1
    · symm
      convert (integral_zero (α := State I) (μ := μ) (G := ℝ)) using 1
      exact integral_congr_ae (Eventually.of_forall fun x =>
        (Complex.nonneg_iff.mp ((signal_psd s x).dotProduct_mulVec_nonneg v)).2.symm)
  apply PosSemidef.of_dotProduct_mulVec_nonneg _ hquad
  rw [isSymmetric_toEuclideanLin_iff.symm, LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  have hv : inner ℂ v ((blockMean μ s).toEuclideanLin v) = quadraticMap (WithLp.ofLp v) (blockMean μ s) := by
    change inner ℂ (WithLp.toLp 2 (WithLp.ofLp v))
      (WithLp.toLp 2 (blockMean μ s *ᵥ WithLp.ofLp v)) = _
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    rfl
  have hreal := Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp (hquad (WithLp.ofLp v))).2.symm
  rw [← inner_conj_symm ((blockMean μ s).toEuclideanLin v) v, hv, hreal]
  exact hreal

private theorem mean_positiveForms :
    ∀ (s : Finset I) (z : I → ℂ),
    (∑ i ∈ s, ∑ j ∈ s, star (z i) * (meanCoefficients μ) i j * z j).im = 0 ∧
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * (meanCoefficients μ) i j * z j).re := by
  intro s z
  have h := (blockMean_psd μ s).dotProduct_mulVec_nonneg (fun i : s => z i.val)
  have he : star (fun i : s => z i.val) ⬝ᵥ (blockMean μ s *ᵥ fun i : s => z i.val) =
      ∑ i ∈ s, ∑ j ∈ s, star (z i) * (meanCoefficients μ) i j * z j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, Pi.star_apply, blockMean, compress,
      Matrix.submatrix_apply]
    rw [← Finset.sum_coe_sort s]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_coe_sort s]
  rw [he] at h
  exact ⟨(Complex.nonneg_iff.mp h).2.symm, (Complex.nonneg_iff.mp h).1⟩

private theorem mean_isDensity [Countable I] : IsDensity (meanCoefficients μ) := by
  have hp := mean_positiveForms μ
  have hpsd := psd_of_quadratic hp
  have hnn (i : I) : 0 ≤ (meanCoefficients μ i i).re := (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := i))).1
  have hmass (s : Finset I) : mass s (meanCoefficients μ) ≤ 1 := by
    rw [← trace_compress s]
    change traceMap (blockMean μ s) ≤ 1
    rw [← integrate_map μ s traceMap]
    calc
      _ ≤ ∫ _ : State I, (1 : ℝ) ∂μ := integral_mono (integrable_map μ s traceMap) (integrable_const _) fun x => by
        change (compress s x.coefficients).trace.re ≤ 1
        rw [trace_compress]
        exact mass_le_one x s
      _ = 1 := by simp
  have hsum : Summable (fun i => (meanCoefficients μ i i).re) := summable_of_sum_le hnn hmass
  refine ⟨psd_traceClass hpsd hsum, hp, hsum, ?_⟩
  let f (i : I) (x : State I) := (x.coefficients i i).re
  have hf (i : I) : AEStronglyMeasurable (f i) μ :=
    (Complex.continuous_re.comp (stateCoefficients_continuous i i)).aestronglyMeasurable
  have hf0 (i : I) (x : State I) : 0 ≤ f i x :=
    (Complex.nonneg_iff.mp ((density_psd x.density).diag_nonneg (i := i))).1
  have hsum1 (x : State I) : (∑' i, f i x) = 1 := x.density.2.2.2
  have hn (x : State I) : (∑' i, ‖f i x‖ₑ) = 1 := by
    simp_rw [Real.enorm_eq_ofReal (hf0 _ x)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => hf0 i x) x.density.2.2.1, hsum1]
    simp
  have hbound : (∑' i, ∫⁻ x, ‖f i x‖ₑ ∂μ) ≠ ⊤ := by
    rw [← lintegral_tsum (fun i => (hf i).enorm)]
    simp_rw [hn]
    simp
  calc
    _ = ∑' i, ∫ x, f i x ∂μ := by
      apply tsum_congr
      intro i
      exact (Complex.reCLM.integral_comp_comm (coeff_integrable μ i i)).symm
    _ = ∫ x, ∑' i, f i x ∂μ := (integral_tsum hf hbound).symm
    _ = 1 := by simp_rw [hsum1]; simp

end Integration

section Donald

variable {I : Type} (μ : Measure (State I)) [IsProbabilityMeasure μ]

private def crossMap {F : Type} [Fintype F] [DecidableEq F] (Z : Matrix F F ℂ) :
    Matrix F F ℂ →ₗ[ℝ] ℝ :=
  traceMap.comp (LinearMap.mulRight ℝ Z)

private def logTrace {F : Type} [Fintype F] [DecidableEq F] (Z : Matrix F F ℂ) : ℝ :=
  (Z * cfc Real.log Z).trace.re

private theorem logTrace_contOn {F : Type} [Fintype F] [DecidableEq F] :
    ContinuousOn (logTrace : Matrix F F ℂ → ℝ) {Z | Z.PosSemidef} := by
  have h := cfc_contOn_psd (F := F) (fun x => x * Real.log x) Set.univ isOpen_univ
    (Set.subset_univ _) Real.continuous_mul_log.continuousOn
  refine (Complex.continuous_re.continuousOn.comp (continuous_id.matrix_trace.continuousOn.comp h
    (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)).congr ?_
  intro Z hZ
  exact congrArg (fun X : Matrix F F ℂ => X.trace.re) (mul_cfc_log Z hZ.isHermitian)

private theorem signal_logTrace_continuous (s : Finset I) : Continuous (fun x : State I => logTrace (signal s x)) :=
  logTrace_contOn.comp_continuous (signal_continuous s) (fun x => signal_psd s x)

private theorem signal_logTrace_integrable (s : Finset I) : Integrable (fun x => logTrace (signal s x)) μ := by
  let K : Set ℝ := (fun x : ℝ => x * Real.log x) '' Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image Real.continuous_mul_log
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  refine Integrable.of_bound (signal_logTrace_continuous s).aestronglyMeasurable (Fintype.card s * C) ?_
  refine Eventually.of_forall fun x => ?_
  let X := signal s x
  have hX := signal_psd s x
  let r := hX.isHermitian.eigenvalues
  have htr : X.trace.re = ∑ i, r i := by
    simpa [Complex.re_sum, r, X] using congrArg Complex.re hX.isHermitian.trace_eq_sum_eigenvalues
  have hT : X.trace.re ≤ 1 := (trace_compress s _).trans_le (mass_le_one x s)
  have hnon (i : s) : 0 ≤ r i := hX.eigenvalues_nonneg i
  have hmem (i : s) : r i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hnon i, (Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ i)).trans (htr ▸ hT)⟩
  change ‖logTrace X‖ ≤ _
  rw [logTrace, re_tr_mul_cfc X X hX.isHermitian, W, Ustar_B_U X hX.isHermitian]
  simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
  calc
    _ ≤ ∑ i : s, ‖r i * Real.log (r i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : s, C := Finset.sum_le_sum fun i _ => hC _ ⟨r i, hmem i, rfl⟩
    _ = _ := by simp [nsmul_eq_mul]

private theorem signal_measurable_relEntropy (s : Finset I) (Y : Matrix s s ℂ) (hY : Y.PosSemidef) :
    Measurable (fun x => finiteRelativeEntropy (signal s x) Y) := by
  simp_rw [fun x => fre_iSup (signal s x) Y (signal_psd s x) hY]
  apply Measurable.iSup
  intro n
  apply ENNReal.measurable_ofReal.comp
  have hcross := (crossMap (cfc (fun x => Real.log (x + 1 / ((n : ℝ) + 1))) Y)).toContinuousLinearMap.continuous
  have htrace := (traceMap (F := s)).toContinuousLinearMap.continuous
  exact (((signal_logTrace_continuous s).sub (hcross.comp (signal_continuous s))).add
    (continuous_const (y := Y.trace.re)) |>.sub (htrace.comp (signal_continuous s))).measurable

/-- The mean acts on a reference kernel exactly when almost every signal does. -/
private theorem mean_support_iff (s : Finset I) (Y : Matrix s s ℂ) (hY : Y.PosSemidef) :
    LinearMap.ker Y.mulVecLin ≤ LinearMap.ker (blockMean μ s).mulVecLin ↔
      ∀ᵐ x ∂μ, LinearMap.ker Y.mulVecLin ≤ LinearMap.ker (signal s x).mulVecLin := by
  let hH := hY.isHermitian
  rw [ker_iff _ _ (blockMean_psd μ s) hH]
  have hSignals (x : State I) := ker_iff (signal s x) Y (signal_psd s x) hH
  simp_rw [hSignals]
  rw [ae_all_iff]
  apply forall_congr'
  intro k
  by_cases hk : hH.eigenvalues k = 0
  · simp only [hk, true_implies]
    let v : s → ℂ := fun j => (hH.eigenvectorUnitary : Matrix s s ℂ) j k
    let L := Complex.reCLM.toLinearMap.comp (quadraticMap v)
    have hL (Z : Matrix s s ℂ) : L Z = (W Z Y hH k k).re :=
      congrArg Complex.re (W_as_dot Z Y hH k).symm
    have hreal (Z : Matrix s s ℂ) (hZ : Z.PosSemidef) : W Z Y hH k k = 0 ↔ L Z = 0 := by
      rw [hL, W_eq_re Z Y hZ hH k, Complex.ofReal_re, Complex.ofReal_eq_zero]
    rw [hreal _ (blockMean_psd μ s), ← integrate_map μ s L]
    rw [integral_eq_zero_iff_of_nonneg (fun x => (hL _ ▸ W_re_nonneg _ _ (signal_psd s x) hH k))
      (integrable_map μ s L)]
    exact eventually_congr (Eventually.of_forall fun x => (hreal _ (signal_psd s x)).symm)
  · simp [hk]

private def blockHolevo (s : Finset I) : ℝ≥0∞ :=
  ∫⁻ x, finiteRelativeEntropy (signal s x) (blockMean μ s) ∂μ

private theorem trD_integrable_integral (s : Finset I) (Y : Matrix s s ℂ) :
    Integrable (fun x => trD (signal s x) Y) μ ∧
      (∫ x, trD (signal s x) Y ∂μ) =
        (∫ x, logTrace (signal s x) ∂μ) - crossMap (cfc Real.log Y) (blockMean μ s) +
          Y.trace.re - (blockMean μ s).trace.re := by
  let f (x : State I) := logTrace (signal s x)
  let g (x : State I) := crossMap (cfc Real.log Y) (signal s x)
  let h (x : State I) := traceMap (signal s x)
  have hform (x : State I) : trD (signal s x) Y = (f x - g x + Y.trace.re) - h x :=
    fre_val (signal s x) Y
  have hf : Integrable f μ := signal_logTrace_integrable μ s
  have hg : Integrable g μ := integrable_map μ s (crossMap (cfc Real.log Y))
  have hh : Integrable h μ := integrable_map μ s traceMap
  simp_rw [hform]
  refine ⟨((hf.sub hg).add (integrable_const _)).sub hh, ?_⟩
  have hconst : Integrable (fun _ : State I => Y.trace.re) μ := integrable_const _
  calc
    _ = (∫ x, f x - g x + Y.trace.re ∂μ) - ∫ x, h x ∂μ :=
      integral_sub ((hf.sub hg).add hconst) hh
    _ = ((∫ x, f x - g x ∂μ) + ∫ _x : State I, Y.trace.re ∂μ) - ∫ x, h x ∂μ :=
      congrArg (· - ∫ x, h x ∂μ) (integral_add (hf.sub hg) hconst)
    _ = ((∫ x, f x ∂μ) - (∫ x, g x ∂μ) + Y.trace.re) - ∫ x, h x ∂μ := by
      rw [integral_sub hf hg, integral_const]
      simp
    _ = _ := by
      change _ - (∫ x, crossMap (cfc Real.log Y) (signal s x) ∂μ) + _ -
        (∫ x, traceMap (signal s x) ∂μ) = _
      rw [integrate_map, integrate_map]
      rfl

private theorem blockRelEntropy_integral (s : Finset I) (Y : Matrix s s ℂ) (hY : Y.PosSemidef)
    (hSupp : ∀ᵐ x ∂μ, LinearMap.ker Y.mulVecLin ≤ LinearMap.ker (signal s x).mulVecLin) :
    (∫⁻ x, finiteRelativeEntropy (signal s x) Y ∂μ) = ENNReal.ofReal
      ((∫ x, logTrace (signal s x) ∂μ) - crossMap (cfc Real.log Y) (blockMean μ s) +
        Y.trace.re - (blockMean μ s).trace.re) := by
  calc
    _ = ∫⁻ x, ENNReal.ofReal (trD (signal s x) Y) ∂μ := lintegral_congr_ae <| hSupp.mono fun x hx => by
      simp [finiteRelativeEntropy, hx, trD]
    _ = ENNReal.ofReal (∫ x, trD (signal s x) Y ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (trD_integrable_integral μ s Y).1
        (hSupp.mono fun x hx => trD_nonneg (signal_psd s x) hY hx)).symm
    _ = _ := by rw [(trD_integrable_integral μ s Y).2]

private theorem blockHolevo_eq (s : Finset I) : blockHolevo μ s =
    ENNReal.ofReal ((∫ x, logTrace (signal s x) ∂μ) - logTrace (blockMean μ s)) := by
  unfold blockHolevo
  rw [blockRelEntropy_integral μ s (blockMean μ s) (blockMean_psd μ s)
    ((mean_support_iff μ s (blockMean μ s) (blockMean_psd μ s)).mp le_rfl)]
  congr 1
  change _ - logTrace (blockMean μ s) + (blockMean μ s).trace.re - (blockMean μ s).trace.re = _
  ring

private theorem blockDonald (s : Finset I) (Y : Matrix s s ℂ) (hY : Y.PosSemidef)
    (hSupp : ∀ᵐ x ∂μ, LinearMap.ker Y.mulVecLin ≤ LinearMap.ker (signal s x).mulVecLin) :
    blockHolevo μ s + finiteRelativeEntropy (blockMean μ s) Y ≤
      ∫⁻ x, finiteRelativeEntropy (signal s x) Y ∂μ := by
  have hker := (mean_support_iff μ s Y hY).mpr hSupp
  rw [blockHolevo_eq, blockRelEntropy_integral μ s Y hY hSupp, finiteRelativeEntropy, if_pos hker]
  have hD : 0 ≤ trD (blockMean μ s) Y := trD_nonneg (blockMean_psd μ s) hY hker
  have hx := (mean_support_iff μ s (blockMean μ s) (blockMean_psd μ s)).mp le_rfl
  have hnon := integral_nonneg_of_ae (hx.mono fun x h => trD_nonneg (signal_psd s x) (blockMean_psd μ s) h)
  rw [(trD_integrable_integral μ s (blockMean μ s)).2, add_sub_cancel_right] at hnon
  change 0 ≤ (∫ x, logTrace (signal s x) ∂μ) - logTrace (blockMean μ s) at hnon
  change ENNReal.ofReal _ + ENNReal.ofReal (trD (blockMean μ s) Y) ≤ _
  rw [← ENNReal.ofReal_add hnon hD]
  apply ENNReal.ofReal_le_ofReal
  rw [trD, fre_val]
  change _ - logTrace (blockMean μ s) +
    (logTrace (blockMean μ s) - crossMap (cfc Real.log Y) (blockMean μ s) +
      Y.trace.re - (blockMean μ s).trace.re) ≤ _
  linarith

end Donald

/-! ## The information radius and the optimal average -/

private theorem relEntropy_compressions_mono {I : Type} {X Y : Matrix I I ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    Monotone (fun s : Finset I => finiteRelativeEntropy (compress s X) (compress s Y)) := by
  intro s t hst
  let f : s → t := fun i => ⟨i.val, hst i.property⟩
  exact relativeEntropy_compress (hX.submatrix (fun i : t => i.val))
    (hY.submatrix (fun i : t => i.val)) f (fun _ _ h => Subtype.ext (congrArg (fun i : t => i.val) h))

private theorem blockHolevo_mono {I : Type} (μ : Measure (State I)) [IsProbabilityMeasure μ] :
    Monotone (blockHolevo μ) := by
  intro s t hst
  apply lintegral_mono
  intro x
  exact relEntropy_compressions_mono (density_psd x.density) (psd_of_quadratic (mean_positiveForms μ)) hst

private theorem holevo_eq_iSup {I : Type} [Countable I] (μ : Measure (State I)) [IsProbabilityMeasure μ] :
    measureHolevo μ = ⨆ s : Finset I, blockHolevo μ s := by
  apply lintegral_iSup_directed_of_measurable
  · exact fun s => signal_measurable_relEntropy s _ (blockMean_psd μ s)
  · intro s t
    exact ⟨s ∪ t, fun x => relEntropy_compressions_mono (density_psd x.density)
      (psd_of_quadratic (mean_positiveForms μ)) Finset.subset_union_left,
      fun x => relEntropy_compressions_mono (density_psd x.density)
      (psd_of_quadratic (mean_positiveForms μ)) Finset.subset_union_right⟩

/-- The integrated Donald bound, with a finite uniform upper bound on the comparisons. -/
private theorem holevo_add_relative_le {I : Type} [Countable I] (μ : Measure (State I))
    [IsProbabilityMeasure μ] (σ : State I) {R : ℝ≥0∞} (hR : R ≠ ⊤)
    (hRσ : ∀ᵐ x ∂μ, stateRelativeEntropyNats x σ ≤ R) :
    measureHolevo μ + extendedRelativeEntropyNats (meanCoefficients μ) σ.coefficients ≤ R := by
  rw [holevo_eq_iSup]
  apply ENNReal.iSup_add_iSup_le
  intro s t
  let u := s ∪ t
  have hfinite (x : State I) : finiteRelativeEntropy (signal u x) (signal u σ) ≤
      stateRelativeEntropyNats x σ := le_iSup (fun v : Finset I => finiteRelativeEntropy (signal v x) (signal v σ)) u
  have hSupp : ∀ᵐ x ∂μ, LinearMap.ker (signal u σ).mulVecLin ≤ LinearMap.ker (signal u x).mulVecLin := by
    filter_upwards [hRσ] with x hx
    by_contra h
    have hle := (hfinite x).trans hx
    rw [finiteRelativeEntropy, if_neg h, top_le_iff] at hle
    exact hR hle
  have h := blockDonald μ u (signal u σ) (signal_psd u σ) hSupp
  calc
    _ ≤ blockHolevo μ u + finiteRelativeEntropy (blockMean μ u) (signal u σ) :=
      add_le_add (blockHolevo_mono μ Finset.subset_union_left)
        (relEntropy_compressions_mono (psd_of_quadratic (mean_positiveForms μ)) (density_psd σ.density)
          Finset.subset_union_right)
    _ ≤ ∫⁻ x, finiteRelativeEntropy (signal u x) (signal u σ) ∂μ := h
    _ ≤ ∫⁻ _x : State I, R ∂μ := lintegral_mono_ae (hRσ.mono fun x hx => (hfinite x).trans hx)
    _ = R := by simp

private theorem finiteRelEntropy_le_limit {F : Type} [Fintype F] [DecidableEq F]
    {X Y : Matrix F F ℂ} {seq : ℕ → Matrix F F ℂ} {r : ℕ → ℝ≥0∞} {R : ℝ≥0∞}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hs : ∀ n, (seq n).PosSemidef)
    (ht : Tendsto seq atTop (𝓝 Y)) (hr : Tendsto r atTop (𝓝 R))
    (hb : ∀ n, finiteRelativeEntropy X (seq n) ≤ r n) : finiteRelativeEntropy X Y ≤ R := by
  rw [fre_iSup _ _ hX hY]
  refine iSup_le fun k => ?_
  refine le_of_tendsto_of_tendsto' (ENNReal.tendsto_ofReal
    (gε_tendsto _ (by positivity) (fun _ => hX) hs hX hY tendsto_const_nhds ht)) hr fun n => ?_
  refine (le_iSup (fun j : ℕ => ENNReal.ofReal (gε X (seq n) (1 / ((j : ℝ) + 1)))) k).trans ?_
  simpa only [← fre_iSup X (seq n) hX (hs n)] using hb n

private theorem mean_is_center {I : Type} [Countable I] [Nonempty I] {A : Set (State I)}
    (hA : A.Nonempty) (hC : setChiCapacity A < ⊤) (μ : GeneralizedEnsemble I)
    (hμ : OptimalMeasure A μ) :
    ∃ M : State I, M.coefficients = meanCoefficients (μ : Measure (State I)) ∧ RadiusCenter A M := by
  let ν : Measure (State I) := μ
  let M : State I := ⟨meanCoefficients ν, mean_isDensity ν⟩
  let δ (n : ℕ) := ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hδpos (n : ℕ) : 0 < δ n := ENNReal.ofReal_pos.mpr (by positivity)
  have hδfin (n : ℕ) : δ n ≠ ⊤ := ENNReal.ofReal_ne_top
  let C := setChiCapacity A
  have happrox (n : ℕ) : ∃ σ : State I, radius A σ ≤ C + δ n := by
    have hEq := (invariant_information_radius A hA ∅ (Set.empty_subset _)).1
    have hsmall : C < C + δ n := by
      simpa using (ENNReal.add_lt_add_left hC.ne (hδpos n) : C + 0 < C + δ n)
    rw [show C = _ from hEq, iInf_lt_iff] at hsmall
    obtain ⟨σ, hσ⟩ := hsmall
    exact ⟨σ.val, (hEq ▸ hσ).le⟩
  choose σ hσ using happrox
  let K : Set (I → I → ℂ) := coefficientBall I
  have hK : IsCompact K := compact_coefficientBall I
  have hmem (n : ℕ) : (σ n).coefficients ∈ K := state_mem_coefficientBall (σ n)
  obtain ⟨Y, _, k, hk, hY⟩ := hK.tendsto_subseq hmem
  have hy (i j : I) : Tendsto (fun n => (σ (k n)).coefficients i j) atTop (𝓝 (Y i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hY i) j
  have hYt (s : Finset I) : Tendsto (fun n => signal s (σ (k n))) atTop (𝓝 (compress s Y)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hy i.val j.val
  have hYForms (s : Finset I) (z : I → ℂ) :
      (∑ i ∈ s, ∑ j ∈ s, star (z i) * Y i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * Y i j * z j).re := by
    have ht := tendsto_finsetSum s fun i _ => tendsto_finsetSum s fun j _ =>
      ((hy i j).const_mul (star (z i))).mul_const (z j)
    have hclosed : IsClosed {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} :=
      (isClosed_eq Complex.continuous_im continuous_const).inter (isClosed_le continuous_const Complex.continuous_re)
    exact hclosed.mem_of_tendsto ht (Eventually.of_forall fun n => (σ (k n)).density.2.1 s z)
  have hYP (s : Finset I) : (compress s Y).PosSemidef := compression_pos hYForms s
  have hradius {x : State I} (hx : x ∈ A) (n : ℕ) : stateRelativeEntropyNats x (σ n) ≤ C + δ n :=
    (le_iSup (fun x : A => stateRelativeEntropyNats x.val (σ n)) ⟨x, hx⟩).trans (hσ n)
  have hMσ (n : ℕ) : extendedRelativeEntropyNats M.coefficients (σ n).coefficients ≤ δ n := by
    have h := holevo_add_relative_le ν (σ n) (ENNReal.add_ne_top.mpr ⟨hC.ne, hδfin n⟩)
      (hμ.1.mono fun x hx => hradius hx n)
    rw [hμ.2] at h
    exact ENNReal.le_of_add_le_add_left hC.ne h
  have hXY (s : Finset I) : compress s Y = signal s M := by
    symm
    apply finiteD_eq_zero_imp (signal_psd s M) (hYP s)
    apply le_antisymm _ bot_le
    refine finiteRelEntropy_le_limit (signal_psd s M) (hYP s) (fun n => signal_psd s (σ (k n)))
      (hYt s) (hδ.comp hk.tendsto_atTop) fun n => ?_
    exact (le_iSup (fun v : Finset I => finiteRelativeEntropy (signal v M) (signal v (σ (k n)))) s).trans (hMσ (k n))
  refine ⟨M, rfl, fun x hx => iSup_le fun s => ?_⟩
  have htR : Tendsto (fun n => C + δ (k n)) atTop (𝓝 C) := by
    simpa using tendsto_const_nhds.add (hδ.comp hk.tendsto_atTop)
  refine finiteRelEntropy_le_limit (signal_psd s x) (signal_psd s M) (fun n => signal_psd s (σ (k n)))
    (by
      change Tendsto (fun n => signal s (σ (k n))) atTop (𝓝 (signal s M))
      rw [← hXY s]
      exact hYt s) htR fun n => ?_
  exact (le_iSup (fun v : Finset I => finiteRelativeEntropy (signal v x) (signal v (σ (k n)))) s).trans (hradius hx (k n))

private theorem optimalAverage_coefficients {I : Type} [Countable I] [Nonempty I]
    {A : Set (State I)} (hA : A.Nonempty) (hC : setChiCapacity A < ⊤) (μ : GeneralizedEnsemble I)
    (hμ : OptimalMeasure A μ) : (optimalAverage A hA).coefficients = meanCoefficients (μ : Measure (State I)) := by
  obtain ⟨M, hM, hMC⟩ := mean_is_center hA hC μ hμ
  have hex : ∃ m, RadiusCenter A m := ⟨M, hMC⟩
  let Ω := optimalAverage A hA
  have hΩ : RadiusCenter A Ω := by
    unfold Ω optimalAverage
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  let ν : Measure (State I) := μ
  have hz : extendedRelativeEntropyNats (meanCoefficients ν) Ω.coefficients ≤ 0 := by
    have h := holevo_add_relative_le ν Ω hC.ne (hμ.1.mono fun x hx => hΩ x hx)
    rw [hμ.2, ← add_zero (setChiCapacity A)] at h
    apply ENNReal.le_of_add_le_add_left hC.ne
    simpa using h
  ext i j
  let s : Finset I := {i, j}
  have he : signal s Ω = blockMean ν s := by
    symm
    apply finiteD_eq_zero_imp (blockMean_psd ν s) (signal_psd s Ω)
    exact le_antisymm ((le_iSup (fun t : Finset I => finiteRelativeEntropy (blockMean ν t) (signal t Ω)) s).trans hz) bot_le
  exact congrArg (fun X : Matrix s s ℂ => X ⟨i, by simp [s]⟩ ⟨j, by simp [s]⟩) he

/-! ## The entropy bound -/

private theorem logTrace_nonpos {F : Type} [Fintype F] [DecidableEq F] {X : Matrix F F ℂ}
    (hX : X.PosSemidef) (ht : X.trace.re ≤ 1) : logTrace X ≤ 0 := by
  let r := hX.isHermitian.eigenvalues
  have hr (i : F) : 0 ≤ r i := hX.eigenvalues_nonneg i
  have htr : X.trace.re = ∑ i, r i := by
    simpa [Complex.re_sum, r] using congrArg Complex.re hX.isHermitian.trace_eq_sum_eigenvalues
  rw [logTrace, re_tr_mul_cfc X X hX.isHermitian, W, Ustar_B_U X hX.isHermitian]
  simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
  exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hr i)
    (Real.log_nonpos (hr i) ((Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i)).trans (htr ▸ ht)))

private theorem holevo_le_mean_entropy {I : Type} [Countable I] (μ : Measure (State I))
    [IsProbabilityMeasure μ] (Ω : State I) (hΩ : Ω.coefficients = meanCoefficients μ) :
    measureHolevo μ ≤ stateEntropyNats Ω := by
  let m (s : Finset I) := mass s Ω.coefficients
  have hm : Tendsto m atTop (𝓝 1) := Ω.density.2.2.2 ▸ Ω.density.2.2.1.hasSum
  have hc : Tendsto (fun s => ENNReal.ofReal (-(m s * Real.log (m s)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (Real.continuous_mul_log.continuousAt.tendsto.comp hm).neg
  have ht := tendsto_atTop_iSup (blockHolevo_mono μ)
  rw [← holevo_eq_iSup] at ht
  have hlim := (tendsto_const_nhds (x := stateEntropyNats Ω)).add hc
  rw [add_zero] at hlim
  refine le_of_tendsto_of_tendsto' ht hlim fun s => ?_
  have hblock : blockMean μ s = signal s Ω := by rw [signal, hΩ, blockMean]
  have htrace : (signal s Ω).trace.re = m s := trace_compress s Ω.coefficients
  have hi : (∫ x, logTrace (signal s x) ∂μ) ≤ 0 := integral_nonpos fun x =>
    logTrace_nonpos (signal_psd s x) ((trace_compress s _).trans_le (mass_le_one x s))
  rw [blockHolevo_eq, hblock]
  calc
    _ ≤ ENNReal.ofReal (-logTrace (signal s Ω)) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (m s * Real.log (m s) - logTrace (signal s Ω) + -(m s * Real.log (m s))) := by
      congr 1
      ring
    _ ≤ finiteEntropy (signal s Ω) + ENNReal.ofReal (-(m s * Real.log (m s))) := by
      rw [finiteEntropy, htrace]
      exact ENNReal.ofReal_add_le
    _ ≤ stateEntropyNats Ω + ENNReal.ofReal (-(m s * Real.log (m s))) :=
      add_le_add_left (le_iSup (fun t : Finset I => finiteEntropy (signal t Ω)) s) _

end OptimalMeasureEntropy

open OptimalMeasureEntropy

/-- Shirokov, Corollary 11 (arXiv:quant-ph/0510073v2). -/
theorem solution {I : Type} [Countable I] [Nonempty I] (A : Set (State I)) (hA : A.Nonempty)
    (_hclosed : IsClosed A) (hfinite : setChiCapacity A < ⊤)
    (hoptimal : ∃ mu, OptimalMeasure A mu) :
    setChiCapacity A ≤ stateEntropyNats (optimalAverage A hA) := by
  obtain ⟨μ, hμ⟩ := hoptimal
  rw [← hμ.2]
  exact holevo_le_mean_entropy (μ : Measure (State I)) _ (optimalAverage_coefficients hA hfinite μ hμ)

end
