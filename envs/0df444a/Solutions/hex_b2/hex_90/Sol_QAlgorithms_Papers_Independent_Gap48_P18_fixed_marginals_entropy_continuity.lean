-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P18.fixed_marginals_entropy_continuity
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T08:43:07.053933+00:00
-- url     : https://prove2.me/submissions/5d07d36f-4f4c-4832-9853-1384530f9333

import Definitions.hex_7a.hex_57.Def_QAlgorithms_Papers_Independent_Gap48_P18
import Theorems.hex_b1.hex_e8.Thm_QAlgorithms_Papers_Independent_Claimed50_P18_finiteEntropy_tendsto
import Theorems.hex_8a.hex_39.Thm_QAlgorithms_Papers_Independent_Claimed50_P18_finiteEntropy_mono_of_posSemidef
import Theorems.hex_7c.hex_9e.Thm_QAlgorithms_Papers_Independent_Claimed50_P18_finiteEntropy_mul_conjTranspose_eq_transpose
import Theorems.hex_22.hex_c2.Thm_HarlowTASI_vonNeumannEntropy_kronecker
import Theorems.hex_4f.hex_b1.Thm_QAlgorithms_Arunachalam_vnEntropy_subadditive
import Theorems.hex_6e.hex_ce.Thm_OAI_GAD_concaveOn_entropy

noncomputable section

open Filter Matrix
open scoped Matrix ComplexOrder ComplexConjugate ENNReal Topology Matrix.Norms.L2Operator Kronecker
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33
  (State IsDensity IsTraceClass NuclearExpansion traceSize productCoeff)
open QAlgorithms.Papers.Independent.Frontier18.P01 (traceFirst traceSecond)
open QAlgorithms.Papers.Independent.Frontier18.P07 (finiteEntropy extendedEntropyNats)
open QAlgorithms.Papers.Independent.Claimed50.P18
  (finiteEntropy_tendsto finiteEntropy_mono_of_posSemidef finiteEntropy_mul_conjTranspose_eq_transpose)
open QAlgorithms.Papers.Independent.Gap48.P18

namespace FixedMarginalsEntropy

attribute [local instance] Classical.propDecidable Classical.decEq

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

private theorem norm_pair_le {I : Type} (x y : Hilbert I) (i j : I) :
    ‖x i * star (y j)‖ ≤ ‖x‖ * ‖y‖ := by
  rw [norm_mul, norm_star]
  exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) x i)
    (lp.norm_apply_le_norm (by norm_num) y j) (norm_nonneg _) (norm_nonneg _)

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
  let e : NuclearExpansion (0 : Matrix I I ℂ) := ⟨fun _ => 0, fun _ => 0, by simp, by simp⟩
  refine le_antisymm ((iInf_le _ e).trans ?_) bot_le
  simp [e]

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

private theorem spectral_cfc {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  rw [hA.cfc_eq]
  rfl

private theorem trace_unitary {n : Type} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ))
    (X : Matrix n n ℂ) : (U * X * star U).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, (Unitary.mem_iff.mp hU).1, one_mul]

private theorem cfc_xlogx {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    cfc (fun x : ℝ => x * Real.log x) A = A * cfc Real.log A := by
  calc
    _ = cfc (id : ℝ → ℝ) A * cfc Real.log A :=
      cfc_mul id Real.log A continuousOn_id (A.finite_real_spectrum.continuousOn Real.log)
    _ = _ := congrArg (fun B => B * cfc Real.log A) (cfc_id ℝ A hA.isSelfAdjoint)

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

private theorem diag_nonneg_state {I : Type} (ρ : State I) (i : I) : 0 ≤ (ρ.coefficients i i).re := by
  have h := (compression_pos ρ.density.2.1 {i}).diag_nonneg (i := ⟨i, by simp⟩)
  exact (Complex.nonneg_iff.mp h).1

private theorem mass_le_one {I : Type} (ρ : State I) (s : Finset I) : mass s ρ.coefficients ≤ 1 := by
  rw [← ρ.density.2.2.2]
  exact ρ.density.2.2.1.sum_le_tsum s fun i _ => diag_nonneg_state ρ i

private theorem mass_tendsto {I : Type} (ρ : State I) :
    Tendsto (mass · ρ.coefficients) atTop (𝓝 1) :=
  ρ.density.2.2.2 ▸ ρ.density.2.2.1.hasSum

private def rect {I J : Type} (s : Finset I) (t : Finset J)
    (X : Matrix (I × J) (I × J) ℂ) : Matrix (s × t) (s × t) ℂ :=
  X.submatrix (fun p => (p.1.val, p.2.val)) (fun p => (p.1.val, p.2.val))

private theorem rect_psd {I J : Type} (s : Finset I) (t : Finset J)
    (omega : State (I × J)) : (rect s t omega.coefficients).PosSemidef :=
  (density_psd omega.density).submatrix _

private theorem extended_eq_rectangles {I J : Type} (omega : State (I × J)) :
    stateEntropyNats omega = ⨆ (s : Finset I) (t : Finset J),
      finiteEntropy (rect s t omega.coefficients) := by
  rw [show stateEntropyNats omega = ⨆ u : Finset (I × J),
    finiteEntropy (compress u omega.coefficients) from by
      unfold stateEntropyNats extendedEntropyNats
      congr with u
      congr 1]
  apply le_antisymm
  · refine iSup_le fun u => ?_
    let s := u.image Prod.fst
    let t := u.image Prod.snd
    let f : u → s × t := fun a =>
      (⟨a.val.1, Finset.mem_image_of_mem _ a.property⟩,
       ⟨a.val.2, Finset.mem_image_of_mem _ a.property⟩)
    have hf : Function.Injective f := fun a b h => Subtype.ext
      (Prod.ext (congrArg (fun p : s × t => p.1.val) h)
        (congrArg (fun p : s × t => p.2.val) h))
    exact (finiteEntropy_compress _ (rect_psd s t omega) f hf).trans
      ((le_iSup (fun t => finiteEntropy (rect s t omega.coefficients)) t).trans
        (le_iSup (fun s => ⨆ t, finiteEntropy (rect s t omega.coefficients)) s))
  · refine iSup_le fun s => iSup_le fun t => ?_
    let u := s ×ˢ t
    let f : s × t → u := fun a => ⟨(a.1.val, a.2.val), Finset.mem_product.mpr
      ⟨a.1.property, a.2.property⟩⟩
    have hf : Function.Injective f := fun a b h => Prod.ext
      (Subtype.ext (congrArg (fun p : u => p.val.1) h))
      (Subtype.ext (congrArg (fun p : u => p.val.2) h))
    exact (finiteEntropy_compress _ (compression_pos omega.density.2.1 u) f hf).trans (le_iSup (fun u => finiteEntropy (compress u omega.coefficients)) u)

private theorem diag_eq_ofReal {I : Type} (rho : State I) (i : I) :
    ((rho.coefficients i i).re : ℂ) = rho.coefficients i i := by
  exact Complex.ext rfl (by
    simpa only [Complex.ofReal_im] using
      (Complex.nonneg_iff.mp ((density_psd rho.density).diag_nonneg (i := i))).2)

private def hilbertProd {I J : Type} (u : Hilbert I) (v : Hilbert J) : Hilbert (I × J) := by
  refine ⟨fun p => u p.1 * v p.2, ?_⟩
  change Memℓp (fun p : I × J => u p.1 * v p.2) 2
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have h (K : Type) (x : Hilbert K) : Summable (fun i => ‖x i‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow] using
    (h I u).mul_of_nonneg (h J v) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)

private theorem hilbertProd_norm {I J : Type} (u : Hilbert I) (v : Hilbert J) :
    ‖hilbertProd u v‖ = ‖u‖ * ‖v‖ := by
  have h (K : Type) (x : Hilbert K) : HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) x
  have hs := (h I u).summable.mul_of_nonneg (h J v).summable
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  have he := (h I u).summable.tsum_mul_tsum (h J v).summable hs
  rw [(h I u).tsum_eq, (h J v).tsum_eq] at he
  have hprod := (h (I × J) (hilbertProd u v)).tsum_eq
  change (∑' p : I × J, ‖u p.1 * v p.2‖ ^ 2) = ‖hilbertProd u v‖ ^ 2 at hprod
  simp only [norm_mul, mul_pow] at hprod
  rw [hprod, ← mul_pow] at he
  nlinarith [norm_nonneg (hilbertProd u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

private theorem product_nuclear {I J : Type} {X : Matrix I I ℂ} {Y : Matrix J J ℂ}
    (hX : IsTraceClass X) (hY : IsTraceClass Y) : IsTraceClass (productCoeff X Y) := by
  obtain ⟨e⟩ := hX
  obtain ⟨f⟩ := hY
  let a := (Nat.pairEquiv : ℕ × ℕ ≃ ℕ).symm
  let left (n : ℕ) := hilbertProd (e.left (a n).1) (f.left (a n).2)
  let right (n : ℕ) := hilbertProd (e.right (a n).1) (f.right (a n).2)
  refine ⟨⟨left, right, ?_, ?_⟩⟩
  · have hs := e.summable.mul_of_nonneg f.summable
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    refine (a.summable_iff.mpr hs).congr fun n => ?_
    simp only [Function.comp_apply, left, right, hilbertProd_norm]
    ring
  · intro i j
    rw [productCoeff, e.coefficients, f.coefficients, tsum_mul_tsum_of_summable_norm
      (nuclear_coeff_norm_summable e i.1 j.1) (nuclear_coeff_norm_summable f i.2 j.2)]
    rw [← a.tsum_eq]
    congr 1
    funext n
    change (e.left (a n).1 i.1 * star (e.right (a n).1 j.1)) *
        (f.left (a n).2 i.2 * star (f.right (a n).2 j.2)) =
      (e.left (a n).1 i.1 * f.left (a n).2 i.2) *
        star (e.right (a n).1 j.1 * f.right (a n).2 j.2)
    simp only [star_mul]
    ring

private theorem product_density {I J : Type} (rho : State I) (sigma : State J) :
    IsDensity (productCoeff rho.coefficients sigma.coefficients) := by
  have hdiag (p : I × J) :
      (productCoeff rho.coefficients sigma.coefficients p p).re =
        (rho.coefficients p.1 p.1).re * (sigma.coefficients p.2 p.2).re := by
    simp only [productCoeff]
    calc
      _ = (((rho.coefficients p.1 p.1).re : ℂ) *
          ((sigma.coefficients p.2 p.2).re : ℂ)).re := by
        rw [diag_eq_ofReal rho p.1, diag_eq_ofReal sigma p.2]
      _ = _ := by rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hs := rho.density.2.2.1.mul_of_nonneg sigma.density.2.2.1
    (diag_nonneg_state rho) (diag_nonneg_state sigma)
  refine ⟨product_nuclear rho.density.1 sigma.density.1, ?_, hs.congr (fun p => (hdiag p).symm), ?_⟩
  · intro u z
    let s := u.image Prod.fst
    let t := u.image Prod.snd
    let a : u → s × t := fun p => ⟨⟨p.val.1, Finset.mem_image_of_mem _ p.property⟩,
      ⟨p.val.2, Finset.mem_image_of_mem _ p.property⟩⟩
    have hp := ((compression_pos rho.density.2.1 s).kronecker
      (compression_pos sigma.density.2.1 t)).submatrix a
    have hq := hp.dotProduct_mulVec_nonneg (fun i => z i.val)
    have hq' : 0 ≤ ∑ i : u, ∑ j : u,
        star (z i.val) * productCoeff rho.coefficients sigma.coefficients i.val j.val * z j.val := by
      simpa only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc,
        Matrix.submatrix_apply, kronecker_apply, compress, a, productCoeff] using hq
    have he : (∑ i : u, ∑ j : u,
        star (z i.val) * productCoeff rho.coefficients sigma.coefficients i.val j.val * z j.val) =
        ∑ i ∈ u, ∑ j ∈ u,
          star (z i) * productCoeff rho.coefficients sigma.coefficients i j * z j := by
      rw [← Finset.sum_attach u (fun i => ∑ j ∈ u,
        star (z i) * productCoeff rho.coefficients sigma.coefficients i j * z j)]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_attach u (fun j =>
        star (z i.val) * productCoeff rho.coefficients sigma.coefficients i.val j * z j)
    rw [he] at hq'
    exact ⟨(Complex.nonneg_iff.mp hq').2.symm, (Complex.nonneg_iff.mp hq').1⟩
  · simp_rw [hdiag]
    rw [← rho.density.2.2.1.tsum_mul_tsum sigma.density.2.2.1 hs,
      rho.density.2.2.2, sigma.density.2.2.2, one_mul]

private def productState {I J : Type} (rho : State I) (sigma : State J) : State (I × J) :=
  ⟨productCoeff rho.coefficients sigma.coefficients, product_density rho sigma⟩

private theorem coupling_iff {I J : Type} (rho : State I) (sigma : State J)
    (omega : State (I × J)) : omega ∈ couplingSet rho sigma ↔
    traceSecond omega.coefficients = rho.coefficients ∧
    traceFirst omega.coefficients = sigma.coefficients := by
  simp [couplingSet, jointMarginalConstraintSet]

private theorem diag_tsum {I : Type} (rho : State I) :
    (∑' i, rho.coefficients i i) = 1 := by
  calc
    (∑' i, rho.coefficients i i) = ∑' i, ((rho.coefficients i i).re : ℂ) :=
      tsum_congr fun i => (diag_eq_ofReal rho i).symm
    _ = 1 := by rw [← Complex.ofReal_tsum, rho.density.2.2.2, Complex.ofReal_one]

private theorem product_mem_coupling {I J : Type} (rho : State I) (sigma : State J) :
    productState rho sigma ∈ couplingSet rho sigma := by
  apply (coupling_iff rho sigma _).2
  constructor <;> ext i j : 2
  · change (∑' k, rho.coefficients i j * sigma.coefficients k k) = rho.coefficients i j
    rw [tsum_mul_left, diag_tsum, mul_one]
  · change (∑' k, rho.coefficients k k * sigma.coefficients i j) = sigma.coefficients i j
    rw [tsum_mul_right, diag_tsum, one_mul]

section FiniteBounds

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private def rawEntropy (A : Matrix n n ℂ) : ℝ := -(A * cfc Real.log A).trace.re

private theorem raw_eq_trace {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    rawEntropy A = (cfc Real.negMulLog A).trace.re := by
  have h := cfc_const_mul (-1 : ℝ) (fun x : ℝ => x * Real.log x) A
    (A.finite_real_spectrum.continuousOn _)
  rw [show Real.negMulLog = (fun x : ℝ => (-1 : ℝ) * (x * Real.log x)) by
      funext x; simp [Real.negMulLog_eq_neg], h, cfc_xlogx _ hA,
    Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  simp [rawEntropy]

private theorem raw_eq_spectral {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    rawEntropy A = HarlowTASI.vonNeumannEntropy A := by
  rw [raw_eq_trace hA, spectral_cfc hA, trace_unitary hA.eigenvectorUnitary.property,
    HarlowTASI.vonNeumannEntropy, dif_pos hA]
  simp [Complex.re_sum]

private theorem raw_eq_bits {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    rawEntropy A = Real.log 2 * QAlgorithms.vnEntropy A := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h : (fun x : ℝ => x * Real.logb 2 x) =
      (fun x : ℝ => (Real.log 2)⁻¹ * (x * Real.log x)) := by
    funext x
    rw [Real.logb, div_eq_mul_inv]
    ring
  rw [QAlgorithms.vnEntropy, h, cfc_const_mul _ _ _ (A.finite_real_spectrum.continuousOn _),
    cfc_xlogx _ hA, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  unfold rawEntropy
  field_simp

omit [DecidableEq n] in
private theorem re_trace_smul (c : ℝ) (A : Matrix n n ℂ) :
    (c • A).trace.re = c * A.trace.re := by
  rw [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

private theorem raw_smul {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) :
    rawEntropy (c • A) = c * rawEntropy A + A.trace.re * Real.negMulLog c := by
  have hscaled : (c • A).IsHermitian := by
    change star (c • A) = c • A
    rw [star_smul, star_trivial, show star A = A from hA.eq]
  rw [raw_eq_trace hscaled, ← cfc_comp_const_mul c Real.negMulLog A
    Real.continuous_negMulLog.continuousOn hA.isSelfAdjoint]
  simp_rw [Real.negMulLog_mul, mul_comm _ (Real.negMulLog c)]
  rw [cfc_add (a := A) (fun x : ℝ => Real.negMulLog c * x) (fun x => c * Real.negMulLog x)
      (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
    cfc_const_mul (Real.negMulLog c) (fun x : ℝ => x) A continuousOn_id,
    show cfc (fun x : ℝ => x) A = A from cfc_id ℝ A hA.isSelfAdjoint,
    cfc_const_mul c Real.negMulLog A Real.continuous_negMulLog.continuousOn,
    Matrix.trace_add, Complex.add_re, re_trace_smul, re_trace_smul, ← raw_eq_trace hA]
  ring

private theorem entropyRaw_eq_raw (A : Matrix n n ℂ) :
    entropyRaw A = rawEntropy A - Real.negMulLog A.trace.re := by
  simp [entropyRaw, rawEntropy, Real.negMulLog_eq_neg]
  ring

private theorem entropyRaw_smul {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) :
    entropyRaw (c • A) = c * entropyRaw A := by
  rw [entropyRaw_eq_raw, entropyRaw_eq_raw, raw_smul hA, re_trace_smul, Real.negMulLog_mul]
  ring

private theorem entropy_toReal {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (finiteEntropy A).toReal = entropyRaw A := ENNReal.toReal_ofReal (entropyRaw_nonneg hA)

private theorem entropyRaw_mono {A B : Matrix n n ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hle : (B - A).PosSemidef) : entropyRaw A ≤ entropyRaw B := by
  apply (ENNReal.ofReal_le_ofReal_iff (entropyRaw_nonneg hB)).mp
  rw [show ENNReal.ofReal (entropyRaw A) = finiteEntropy A from rfl,
    show ENNReal.ofReal (entropyRaw B) = finiteEntropy B from rfl,
    finiteEntropy_eq hA, finiteEntropy_eq hB]
  exact finiteEntropy_mono_of_posSemidef hA hle

private theorem entropyRaw_add_ge {A B : Matrix n n ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : entropyRaw A + entropyRaw B ≤ entropyRaw (A + B) := by
  by_cases hz : A.trace.re = 0 ∨ B.trace.re = 0
  · rcases hz with hz | hz
    · have h0 : A.trace = 0 := Complex.ext (by simpa using hz)
        (by simpa using (Complex.nonneg_iff.mp hA.trace_nonneg).2.symm)
      simp [hA.trace_eq_zero_iff.mp h0, entropyRaw]
    · have h0 : B.trace = 0 := Complex.ext (by simpa using hz)
        (by simpa using (Complex.nonneg_iff.mp hB.trace_nonneg).2.symm)
      simp [hB.trace_eq_zero_iff.mp h0, entropyRaw]
  push Not at hz
  let a := A.trace.re
  let b := B.trace.re
  have ha : 0 < a := lt_of_le_of_ne (Complex.nonneg_iff.mp hA.trace_nonneg).1 hz.1.symm
  have hb : 0 < b := lt_of_le_of_ne (Complex.nonneg_iff.mp hB.trace_nonneg).1 hz.2.symm
  have hab := add_pos ha hb
  let U := a⁻¹ • A
  let V := b⁻¹ • B
  have hU : U.PosSemidef := hA.smul (inv_nonneg.mpr ha.le)
  have hV : V.PosSemidef := hB.smul (inv_nonneg.mpr hb.le)
  have hconc := OAI.GAD.concaveOn_entropy.2 (show U ∈ {X | X.PosSemidef} from hU)
    (show V ∈ {X | X.PosSemidef} from hV)
    (show 0 ≤ a / (a + b) by positivity) (show 0 ≤ b / (a + b) by positivity)
    (by rw [← add_div, div_self hab.ne'])
  have he : (a / (a + b)) • U + (b / (a + b)) • V = (a + b)⁻¹ • (A + B) := by
    dsimp only [U, V]
    rw [smul_add, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> field_simp [ha.ne', hb.ne', hab.ne']
  rw [he] at hconc
  have h1 : (U.trace).re = 1 := by dsimp only [U]; rw [re_trace_smul]; exact inv_mul_cancel₀ ha.ne'
  have h2 : (V.trace).re = 1 := by dsimp only [V]; rw [re_trace_smul]; exact inv_mul_cancel₀ hb.ne'
  have hUV : (((a + b)⁻¹ • (A + B)).trace).re = 1 := by
    rw [re_trace_smul, Matrix.trace_add, Complex.add_re]; exact inv_mul_cancel₀ hab.ne'
  have hraw {X : Matrix n n ℂ} (hX : X.PosSemidef) (ht : X.trace.re = 1) :
      OAI.GAD.entropy X = entropyRaw X := by
    rw [OAI.GAD.entropy, ← raw_eq_trace hX.isHermitian, entropyRaw_eq_raw, ht,
      Real.negMulLog_one, sub_zero]
  rw [hraw hU h1, hraw hV h2, hraw ((hA.add hB).smul (inv_nonneg.mpr hab.le)) hUV] at hconc
  simp only [U, V, smul_eq_mul, entropyRaw_smul hA.isHermitian,
    entropyRaw_smul hB.isHermitian, entropyRaw_smul (hA.add hB).isHermitian] at hconc
  have hm := mul_le_mul_of_nonneg_right hconc hab.le
  field_simp [ha.ne', hb.ne', hab.ne'] at hm
  exact hm

private theorem entropyRaw_kronecker {A : Matrix n n ℂ} {B : Matrix m m ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    entropyRaw (A ⊗ₖ B) = B.trace.re * entropyRaw A + A.trace.re * entropyRaw B := by
  have himA := (Complex.nonneg_iff.mp hA.trace_nonneg).2
  have himB := (Complex.nonneg_iff.mp hB.trace_nonneg).2
  simp only [entropyRaw_eq_raw]
  rw [raw_eq_spectral (hA.kronecker hB).isHermitian,
    HarlowTASI.vonNeumannEntropy_kronecker A B hA.isHermitian hB.isHermitian,
    ← raw_eq_spectral hA.isHermitian, ← raw_eq_spectral hB.isHermitian,
    trace_kronecker, Complex.mul_re, ← himA, ← himB, zero_mul, sub_zero, Real.negMulLog_mul]
  ring

end FiniteBounds

private theorem product_entropy_lower {I J : Type} (rho : State I) (sigma : State J)
    (s : Finset I) (t : Finset J) :
    ENNReal.ofReal (mass t sigma.coefficients * entropyRaw (compress s rho.coefficients) +
      mass s rho.coefficients * entropyRaw (compress t sigma.coefficients)) ≤
      stateEntropyNats (productState rho sigma) := by
  rw [← trace_compress, ← trace_compress, ← entropyRaw_kronecker
    (compression_pos rho.density.2.1 s) (compression_pos sigma.density.2.1 t),
    extended_eq_rectangles]
  exact (le_iSup (fun t => finiteEntropy (rect s t (productState rho sigma).coefficients)) t).trans
    (le_iSup (fun s => ⨆ t, finiteEntropy (rect s t (productState rho sigma).coefficients)) s)

private theorem entropy_finite_of_product {I J : Type} (rho : State I) (sigma : State J)
    (h : stateEntropyNats (productState rho sigma) < ⊤) :
    stateEntropyNats rho < ⊤ ∧ stateEntropyNats sigma < ⊤ := by
  have posMass {K : Type} (tau : State K) : ∃ u : Finset K, 0 < mass u tau.coefficients :=
    ((mass_tendsto tau).eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  obtain ⟨s₀, hs⟩ := posMass rho
  obtain ⟨t₀, ht⟩ := posMass sigma
  have hm {K : Type} (tau : State K) (u : Finset K) : 0 ≤ mass u tau.coefficients :=
    Finset.sum_nonneg fun i _ => diag_nonneg_state tau i
  let R := (stateEntropyNats (productState rho sigma)).toReal
  have hbound (s : Finset I) (t : Finset J) :
      mass t sigma.coefficients * entropyRaw (compress s rho.coefficients) +
      mass s rho.coefficients * entropyRaw (compress t sigma.coefficients) ≤ R := by
    apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    rw [ENNReal.ofReal_toReal h.ne]
    exact product_entropy_lower rho sigma s t
  constructor
  · refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := R / mass t₀ sigma.coefficients))
    unfold stateEntropyNats extendedEntropyNats
    apply iSup_le
    intro s
    apply ENNReal.ofReal_le_ofReal
    change entropyRaw (compress s rho.coefficients) ≤ _
    apply (le_div_iff₀ ht).2
    have hp := mul_nonneg (hm rho s) (entropyRaw_nonneg (compression_pos sigma.density.2.1 t₀))
    linarith [hbound s t₀]
  · refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := R / mass s₀ rho.coefficients))
    unfold stateEntropyNats extendedEntropyNats
    apply iSup_le
    intro t
    apply ENNReal.ofReal_le_ofReal
    change entropyRaw (compress t sigma.coefficients) ≤ _
    apply (le_div_iff₀ hs).2
    have hp := mul_nonneg (hm sigma t) (entropyRaw_nonneg (compression_pos rho.density.2.1 s₀))
    linarith [hbound s₀ t]

private theorem interpolate_finite (f : ℝ → ℝ) {S : Set ℝ} (hS : S.Finite) :
    ∃ q : Polynomial ℝ, Set.EqOn q.eval f S := by
  refine ⟨Lagrange.interpolate hS.toFinset id f, fun x hx => ?_⟩
  exact Lagrange.eval_interpolate_at_node f (fun _ _ _ _ e => e) (hS.mem_toFinset.mpr hx)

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

private theorem add_flip_eq {k l : Type} [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l]
    (A : Matrix (k ⊕ l) (k ⊕ l) ℂ) : A + flipDiag * A * flipDiagᴴ = (2 : ℝ) • pinched A := by
  rw [flipDiag_selfAdjoint]
  unfold flipDiag
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Complex.real_smul]
  cases i <;> cases j <;> simp [pinched, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂] <;> ring

section Blocks

private theorem raw_reindex {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {X : Matrix n n ℂ} (hX : X.IsHermitian) (e : m ≃ n) :
    rawEntropy (X.submatrix e e) = rawEntropy X := by
  let φ : Matrix n n ℂ →⋆ₐ[ℝ] Matrix m m ℂ :=
    { (reindexAlgEquiv ℝ ℂ e.symm).toAlgHom with
      map_star' := fun M => (conjTranspose_reindex e.symm e.symm M).symm }
  change -(φ X * cfc Real.log (φ X)).trace.re = _
  rw [← φ.map_cfc _ X (X.finite_real_spectrum.continuousOn _)
      φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional hX.isSelfAdjoint
      (hX.isSelfAdjoint.map φ), ← map_mul]
  congr 2
  exact e.sum_comp fun i => (X * cfc Real.log X) i i

private theorem re_trace_reindex {n m : Type} [Fintype n] [Fintype m]
    (X : Matrix n n ℂ) (e : m ≃ n) : (X.submatrix e e).trace.re = X.trace.re :=
  congrArg Complex.re (e.sum_comp fun i => X i i)

private theorem raw_unitary {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (U : unitary (Matrix n n ℂ)) :
    rawEntropy ((U : Matrix n n ℂ) * A * star (U : Matrix n n ℂ)) = rawEntropy A := by
  let φ : Matrix n n ℂ →⋆ₐ[ℝ] Matrix n n ℂ := (Unitary.conjStarAlgAut ℝ _ U).toStarAlgHom
  change -(φ A * cfc Real.log (φ A)).trace.re = _
  rw [← φ.map_cfc _ A (A.finite_real_spectrum.continuousOn _)
    φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional hA.isSelfAdjoint
    (hA.isSelfAdjoint.map φ), ← map_mul]
  unfold rawEntropy
  change -(((U : Matrix n n ℂ) * (A * cfc Real.log A) * star (U : Matrix n n ℂ))).trace.re = _
  rw [trace_unitary U.property]

private theorem entropyRaw_gram {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (W : Matrix n m ℂ) : entropyRaw (W * Wᴴ) = entropyRaw ((Wᴴ * W)ᵀ) := by
  have he : Wᵀ * Wᵀᴴ = (Wᴴ * W)ᵀ := by
    rw [transpose_mul, transpose_conjTranspose]
    rfl
  have h := finiteEntropy_mul_conjTranspose_eq_transpose W
  rw [he, ← finiteEntropy_eq (posSemidef_self_mul_conjTranspose W),
    ← finiteEntropy_eq (posSemidef_conjTranspose_mul_self W).transpose] at h
  simpa only [entropy_toReal (posSemidef_self_mul_conjTranspose W),
    entropy_toReal (posSemidef_conjTranspose_mul_self W).transpose] using congrArg ENNReal.toReal h

variable {k l : Type} [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l]

omit [DecidableEq k] [DecidableEq l] in
private theorem trace_blocks (A : Matrix (k ⊕ l) (k ⊕ l) ℂ) :
    A.trace.re = A.toBlocks₁₁.trace.re + A.toBlocks₂₂.trace.re := by
  simp [Matrix.trace, Fintype.sum_sum_type, toBlocks₁₁, toBlocks₂₂]

/-- The trace-weighted entropy of a compression and of its complementary block
is bounded by the trace-weighted entropy of the original matrix. -/
private theorem entropyRaw_blocks_ge {A : Matrix (k ⊕ l) (k ⊕ l) ℂ} (hA : A.PosSemidef) :
    entropyRaw A.toBlocks₁₁ + entropyRaw A.toBlocks₂₂ ≤ entropyRaw A := by
  let R := CFC.sqrt A
  have hRA : R * Rᴴ = A := sqrt_gram hA
  let U := R.submatrix Sum.inl id
  let V := R.submatrix Sum.inr id
  have hU : U * Uᴴ = A.toBlocks₁₁ := by
    simp only [U, conjTranspose_submatrix, toBlocks₁₁]
    rw [← Matrix.submatrix_mul R Rᴴ Sum.inl id Sum.inl Function.bijective_id, hRA]
    rfl
  have hV : V * Vᴴ = A.toBlocks₂₂ := by
    simp only [V, conjTranspose_submatrix, toBlocks₂₂]
    rw [← Matrix.submatrix_mul R Rᴴ Sum.inr id Sum.inr Function.bijective_id, hRA]
    rfl
  have hsum : Uᴴ * U + Vᴴ * V = Rᴴ * R := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, U, V,
      Matrix.submatrix_apply, id_eq, Fintype.sum_sum_type]
  rw [← hU, ← hV, ← hRA, entropyRaw_gram U, entropyRaw_gram V, entropyRaw_gram R,
    ← hsum, transpose_add]
  exact entropyRaw_add_ge (posSemidef_conjTranspose_mul_self U).transpose
    (posSemidef_conjTranspose_mul_self V).transpose

private theorem rawEntropy_blocks_le {X : Matrix (k ⊕ l) (k ⊕ l) ℂ} (hX : X.PosSemidef) :
    rawEntropy X ≤ rawEntropy X.toBlocks₁₁ + rawEntropy X.toBlocks₂₂ := by
  let U : Matrix (k ⊕ l) (k ⊕ l) ℂ := flipDiag
  have hU : Uᴴ = U := flipDiag_selfAdjoint
  have hUU : U * U = 1 := by
    rw [show U = diagonal (Sum.elim (fun _ : k => (1 : ℂ)) (fun _ : l => -1)) from rfl,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    cases i <;> simp
  have hu : U ∈ unitary (Matrix (k ⊕ l) (k ⊕ l) ℂ) := by
    rw [Unitary.mem_iff]
    change Uᴴ * U = 1 ∧ U * Uᴴ = 1
    rw [hU, hUU]
    exact ⟨rfl, rfl⟩
  let Y := U * X * Uᴴ
  have hY : Y.PosSemidef := hX.mul_mul_conjTranspose_same _
  have hXY : X + Y = (2 : ℝ) • pinched X := add_flip_eq X
  have havg : (1/2 : ℝ) • X + (1/2 : ℝ) • Y = pinched X := by
    rw [← smul_add, hXY, smul_smul]
    norm_num
  have hP : (pinched X).PosSemidef := havg ▸ (hX.smul (by norm_num : (0 : ℝ) ≤ 1/2)).add
    (hY.smul (by norm_num : (0 : ℝ) ≤ 1/2))
  have hc := OAI.GAD.concaveOn_entropy.2 (show X ∈ {A | A.PosSemidef} from hX)
    (show Y ∈ {A | A.PosSemidef} from hY)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num)
    (by norm_num : (1/2 : ℝ) + 1/2 = 1)
  rw [havg] at hc
  have hYP : rawEntropy Y = rawEntropy X := raw_unitary hX.isHermitian ⟨U, hu⟩
  change (1/2 : ℝ) * OAI.GAD.entropy X + (1/2 : ℝ) * OAI.GAD.entropy Y ≤
    OAI.GAD.entropy (pinched X) at hc
  simp only [OAI.GAD.entropy, ← raw_eq_trace hX.isHermitian, ← raw_eq_trace hY.isHermitian,
    ← raw_eq_trace hP.isHermitian, hYP] at hc
  have hb : rawEntropy (pinched X) = rawEntropy X.toBlocks₁₁ + rawEntropy X.toBlocks₂₂ := by
    unfold rawEntropy pinched
    have h₁ : X.toBlocks₁₁.IsHermitian := (hX.submatrix Sum.inl).isHermitian
    have h₂ : X.toBlocks₂₂.IsHermitian := (hX.submatrix Sum.inr).isHermitian
    rw [cfc_blocks _ h₁ h₂, fromBlocks_multiply]
    simp [Matrix.trace, Fintype.sum_sum_type, add_comm]
  linarith [hc, hb]

private theorem entropyRaw_blocks_le {X : Matrix (k ⊕ l) (k ⊕ l) ℂ} (hX : X.PosSemidef) :
    entropyRaw X ≤ entropyRaw X.toBlocks₁₁ + entropyRaw X.toBlocks₂₂ +
      Real.negMulLog X.toBlocks₁₁.trace.re + Real.negMulLog X.toBlocks₂₂.trace.re -
        Real.negMulLog X.trace.re := by
  simp only [entropyRaw_eq_raw]
  linarith [rawEntropy_blocks_le hX]

end Blocks

private theorem PSD_sum {n β : Type} [Fintype n] [DecidableEq n]
    (Z : β → Matrix n n ℂ) (s : Finset β) (hZ : ∀ j ∈ s, (Z j).PosSemidef) :
    (∑ j ∈ s, Z j).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  exact Finset.sum_nonneg fun j hj => (hZ j hj).nonneg

section Marginals

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
private theorem traceRight_pos {A : Matrix (n × m) (n × m) ℂ} (hA : A.PosSemidef) :
    (QAlgorithms.traceRight A).PosSemidef := by
  rw [show QAlgorithms.traceRight A = ∑ j : m, A.submatrix (fun i => (i, j)) (fun i => (i, j)) by
    ext i k; simp [QAlgorithms.traceRight, Matrix.sum_apply]]
  exact PSD_sum _ _ fun j _ => hA.submatrix _

omit [DecidableEq n] in
private theorem traceLeft_pos {A : Matrix (n × m) (n × m) ℂ} (hA : A.PosSemidef) :
    (QAlgorithms.traceLeft A).PosSemidef := by
  rw [show QAlgorithms.traceLeft A = ∑ i : n, A.submatrix (fun j => (i, j)) (fun j => (i, j)) by
    ext j k; simp [QAlgorithms.traceLeft, Matrix.sum_apply]]
  exact PSD_sum _ _ fun i _ => hA.submatrix _

omit [DecidableEq n] [DecidableEq m] in
private theorem trace_traceRight (A : Matrix (n × m) (n × m) ℂ) :
    (QAlgorithms.traceRight A).trace = A.trace := by
  simp [QAlgorithms.traceRight, Matrix.trace, Fintype.sum_prod_type]

omit [DecidableEq n] [DecidableEq m] in
private theorem trace_traceLeft (A : Matrix (n × m) (n × m) ℂ) :
    (QAlgorithms.traceLeft A).trace = A.trace := by
  simp only [QAlgorithms.traceLeft, Matrix.trace, Fintype.sum_prod_type]
  exact Finset.sum_comm

private theorem entropyRaw_subadd {X : Matrix (n × m) (n × m) ℂ} (hX : X.PosSemidef) :
    entropyRaw X ≤ entropyRaw (QAlgorithms.traceRight X) + entropyRaw (QAlgorithms.traceLeft X) := by
  let x := X.trace.re
  have hx0 : 0 ≤ x := (Complex.nonneg_iff.mp hX.trace_nonneg).1
  rcases hx0.eq_or_lt with hx | hx
  · have ht : X.trace = 0 := Complex.ext (by simpa using hx.symm)
        (by simpa using (Complex.nonneg_iff.mp hX.trace_nonneg).2.symm)
    rw [hX.trace_eq_zero_iff.mp ht]
    have hR : QAlgorithms.traceRight (0 : Matrix (n × m) (n × m) ℂ) = 0 := by
      ext i j; simp [QAlgorithms.traceRight]
    have hL : QAlgorithms.traceLeft (0 : Matrix (n × m) (n × m) ℂ) = 0 := by
      ext i j; simp [QAlgorithms.traceLeft]
    simp [hR, hL, entropyRaw]
  let Y := x⁻¹ • X
  have hY : Y.PosSemidef := hX.smul (inv_nonneg.mpr hx.le)
  have hYr : Y.trace.re = 1 := by
    change (x⁻¹ • X).trace.re = 1
    rw [re_trace_smul]
    exact inv_mul_cancel₀ hx.ne'
  have hYt : Y.trace = 1 := Complex.ext (by simpa using hYr)
    (by simpa using (Complex.nonneg_iff.mp hY.trace_nonneg).2.symm)
  have h := QAlgorithms.Arunachalam.vnEntropy_subadditive Y ⟨hY, hYt⟩
  have hbits {r : Type} [Fintype r] [DecidableEq r] {Z : Matrix r r ℂ}
      (hZ : Z.PosSemidef) (hZt : Z.trace.re = 1) :
      entropyRaw Z = Real.log 2 * QAlgorithms.vnEntropy Z := by
    rw [entropyRaw_eq_raw, hZt, Real.negMulLog_one, sub_zero, raw_eq_bits hZ.isHermitian]
  have hh := mul_le_mul_of_nonneg_left h (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  rw [mul_add, ← hbits hY hYr, ← hbits (traceRight_pos hY) (by rwa [trace_traceRight]),
    ← hbits (traceLeft_pos hY) (by rwa [trace_traceLeft])] at hh
  have hr : QAlgorithms.traceRight Y = x⁻¹ • QAlgorithms.traceRight X := by
    ext i j
    simp [Y, QAlgorithms.traceRight, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
  have hl : QAlgorithms.traceLeft Y = x⁻¹ • QAlgorithms.traceLeft X := by
    ext i j
    simp [Y, QAlgorithms.traceLeft, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
  rw [hr, hl] at hh
  change entropyRaw (x⁻¹ • X) ≤ _ at hh
  rw [entropyRaw_smul hX.isHermitian, entropyRaw_smul (traceRight_pos hX).isHermitian,
    entropyRaw_smul (traceLeft_pos hX).isHermitian, ← mul_add] at hh
  exact le_of_mul_le_mul_left hh (inv_pos.mpr hx)

end Marginals

private theorem pos_sum_subfamily {n β : Type} [Fintype n] [DecidableEq n]
    (Z : β → Matrix n n ℂ) (hZ : ∀ j, (Z j).PosSemidef)
    (hs : ∀ i j, Summable (fun k => Z k i j)) (t : Finset β) :
    (Matrix.of (fun i j => ∑' k, Z k i j) - ∑ k ∈ t, Z k).PosSemidef := by
  let B (v : Finset β) : Matrix n n ℂ := ∑ k ∈ v, Z k
  have hlim : Tendsto B atTop (𝓝 (Matrix.of (fun i j => ∑' k, Z k i j))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [B, Matrix.sum_apply, Matrix.of_apply, HasSum, SummationFilter.unconditional_filter] using (hs i j).hasSum
  have hc : IsClosed {A : Matrix n n ℂ | 0 ≤ A} := CStarAlgebra.isClosed_nonneg
  apply Matrix.nonneg_iff_posSemidef.mp
  refine hc.mem_of_tendsto (hlim.sub tendsto_const_nhds) ?_
  filter_upwards [eventually_ge_atTop t] with u hu
  change 0 ≤ B u - B t
  apply Matrix.nonneg_iff_posSemidef.mpr
  have hsum : (∑ k ∈ u \ t, Z k) + B t = B u := Finset.sum_sdiff hu
  rw [← hsum, add_sub_cancel_right]
  exact PSD_sum _ _ fun k _ => hZ k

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

private theorem summable_slice {L K : Type} (omega : State L) (a b : K → L)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    Summable (fun k => omega.coefficients (a k) (b k)) := by
  obtain ⟨M, v, hv⟩ := gramRepresentation (density_psd omega.density)
  apply Summable.of_norm
  have hbound (k : K) : ‖omega.coefficients (a k) (b k)‖ ≤
      ((omega.coefficients (a k) (a k)).re + (omega.coefficients (b k) (b k)).re) / 2 := by
    rw [gram_diag v hv, gram_diag v hv]
    linarith [gram_entry_le v hv (a k) (b k), sq_nonneg (‖v (a k)‖ - ‖v (b k)‖)]
  exact (((omega.density.2.2.1.comp_injective ha).add
    (omega.density.2.2.1.comp_injective hb)).div_const 2).of_nonneg_of_le
      (fun _ => norm_nonneg _) hbound

private theorem finite_right_dominated {I J : Type} {rho : State I} {sigma : State J}
    {omega : State (I × J)} (h : omega ∈ couplingSet rho sigma) (s : Finset I) (t : Finset J) :
    (compress s rho.coefficients - QAlgorithms.traceRight (rect s t omega.coefficients)).PosSemidef := by
  let Z (k : J) : Matrix s s ℂ := omega.coefficients.submatrix (fun i : s => (i.val, k))
    (fun i : s => (i.val, k))
  have hs (i j : s) : Summable (fun k => Z k i j) := summable_slice omega
    (fun k => (i.val, k)) (fun k => (j.val, k)) (fun _ _ e => congrArg Prod.snd e)
    (fun _ _ e => congrArg Prod.snd e)
  have hd := pos_sum_subfamily Z (fun k => (density_psd omega.density).submatrix _) hs t
  have hρ := (coupling_iff rho sigma omega).mp h |>.1
  have he : Matrix.of (fun i j => ∑' k, Z k i j) = compress s rho.coefficients := by
    rw [← hρ]
    rfl
  have hf : ∑ k ∈ t, Z k = QAlgorithms.traceRight (rect s t omega.coefficients) := by
    ext i j
    simp only [Matrix.sum_apply, QAlgorithms.traceRight, Matrix.of_apply]
    exact (Finset.sum_attach t (fun k => omega.coefficients (i.val, k) (j.val, k))).symm
  rwa [he, hf] at hd

private theorem finite_left_dominated {I J : Type} {rho : State I} {sigma : State J}
    {omega : State (I × J)} (h : omega ∈ couplingSet rho sigma) (s : Finset I) (t : Finset J) :
    (compress t sigma.coefficients - QAlgorithms.traceLeft (rect s t omega.coefficients)).PosSemidef := by
  let Z (k : I) : Matrix t t ℂ := omega.coefficients.submatrix (fun i : t => (k, i.val))
    (fun i : t => (k, i.val))
  have hs (i j : t) : Summable (fun k => Z k i j) := summable_slice omega
    (fun k => (k, i.val)) (fun k => (k, j.val)) (fun _ _ e => congrArg Prod.fst e)
    (fun _ _ e => congrArg Prod.fst e)
  have hd := pos_sum_subfamily Z (fun k => (density_psd omega.density).submatrix _) hs s
  have hσ := (coupling_iff rho sigma omega).mp h |>.2
  have he : Matrix.of (fun i j => ∑' k, Z k i j) = compress t sigma.coefficients := by
    rw [← hσ]
    rfl
  have hf : ∑ k ∈ s, Z k = QAlgorithms.traceLeft (rect s t omega.coefficients) := by
    ext i j
    simp only [Matrix.sum_apply, QAlgorithms.traceLeft, Matrix.of_apply]
    exact (Finset.sum_attach s (fun k => omega.coefficients (k, i.val) (k, j.val))).symm
  rwa [he, hf] at hd

private def splitFinset {I : Type} [DecidableEq I] (u s : Finset I) :
    ((u ∩ s : Finset I) ⊕ (u \ s : Finset I)) ≃ u :=
  (Equiv.sumCongr
    (show (↑(u ∩ s : Finset I)) ≃ {i : u // i.val ∈ s} from
        { toFun := fun i => ⟨⟨i.val, (Finset.mem_inter.mp i.property).1⟩, (Finset.mem_inter.mp i.property).2⟩
          invFun := fun i => ⟨i.val.val, Finset.mem_inter.mpr ⟨i.val.property, i.property⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
    (show (↑(u \ s : Finset I)) ≃ {i : u // ¬ i.val ∈ s} from
      { toFun := fun i => ⟨⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩, (Finset.mem_sdiff.mp i.property).2⟩
        invFun := fun i => ⟨i.val.val, Finset.mem_sdiff.mpr ⟨i.val.property, i.property⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })).trans (Equiv.sumCompl (fun i : u => i.val ∈ s))

private theorem partition_reference {I : Type} (rho : State I) (u s : Finset I)
    (hd : Disjoint u s) :
    entropyRaw (compress s rho.coefficients) + entropyRaw (compress u rho.coefficients) ≤
      entropyRaw (compress (s ∪ u) rho.coefficients) := by
  let e : (s ⊕ u) ≃ (s ∪ u : Finset I) :=
    { toFun := Sum.elim (fun i : s => ⟨i.val, Finset.mem_union_left _ i.property⟩)
        (fun i : u => ⟨i.val, Finset.mem_union_right _ i.property⟩)
      invFun := fun i => if hi : i.val ∈ s then Sum.inl ⟨i.val, hi⟩
        else Sum.inr ⟨i.val, (Finset.mem_union.mp i.property).resolve_left hi⟩
      left_inv := by
        intro i
        cases i with
        | inl i => exact dif_pos i.property
        | inr i => exact dif_neg (fun h => Finset.disjoint_left.mp hd i.property h)
      right_inv := by
        intro i
        by_cases hi : i.val ∈ s <;> simp only [hi, dif_pos] <;> rfl }
  let A := compress (s ∪ u) rho.coefficients
  have hA := compression_pos rho.density.2.1 (s ∪ u)
  have h := entropyRaw_blocks_ge (hA.submatrix e)
  change entropyRaw (compress s rho.coefficients) + entropyRaw (compress u rho.coefficients) ≤
    entropyRaw (A.submatrix e e) at h
  have he : entropyRaw (A.submatrix e e) = entropyRaw A := by
    rw [entropyRaw_eq_raw, entropyRaw_eq_raw, raw_reindex (show A.IsHermitian from hA.isHermitian),
      re_trace_reindex]
  exact h.trans_eq he

private theorem mix_correction_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a + b ≤ 1) :
    Real.negMulLog a + Real.negMulLog b - Real.negMulLog (a + b) ≤ b + Real.negMulLog b := by
  suffices h : Real.negMulLog a - Real.negMulLog (a + b) ≤ b by linarith
  have h₁ : Real.negMulLog a - Real.negMulLog (a + b) =
      a * (Real.log (a + b) - Real.log a) + b * Real.log (a + b) := by
    simp only [Real.negMulLog_def]
    ring
  rw [h₁]
  have hb' := mul_nonpos_of_nonneg_of_nonpos hb (Real.log_nonpos (add_nonneg ha hb) ht)
  rcases ha.eq_or_lt with hz | ha
  · simp only [← hz, zero_mul, zero_add] at hb' ⊢
    linarith
  have hsum := add_pos_of_pos_of_nonneg ha hb
  have h := Real.log_le_sub_one_of_pos (div_pos hsum ha)
  rw [Real.log_div hsum.ne' ha.ne'] at h
  have hp := mul_le_mul_of_nonneg_left h ha.le
  have hc : a * ((a + b) / a - 1) = b := by
    field_simp [ha.ne']
    ring
  linarith

private theorem partition_bound {n k l : Type} [Fintype n] [Fintype k] [Fintype l]
    [DecidableEq n] [DecidableEq k] [DecidableEq l] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) (hm : A.trace.re ≤ 1) (e : (k ⊕ l) ≃ n) :
    let X := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
    let Y := A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
    entropyRaw A ≤ entropyRaw X + entropyRaw Y + (Y.trace.re + Real.negMulLog Y.trace.re) := by
  let B := A.submatrix e e
  have hB := hA.submatrix e
  have h := entropyRaw_blocks_le hB
  have hmass : B.toBlocks₁₁.trace.re + B.toBlocks₂₂.trace.re ≤ 1 := by
    rw [← trace_blocks, re_trace_reindex]
    exact hm
  have hx : B.toBlocks₁₁.PosSemidef := hB.submatrix Sum.inl
  have hy : B.toBlocks₂₂.PosSemidef := hB.submatrix Sum.inr
  have hc := mix_correction_le (Complex.nonneg_iff.mp hx.trace_nonneg).1
    (Complex.nonneg_iff.mp hy.trace_nonneg).1 hmass
  rw [← trace_blocks] at hc
  have hs : entropyRaw B = entropyRaw A := by
    rw [entropyRaw_eq_raw, entropyRaw_eq_raw, raw_reindex hA.isHermitian, re_trace_reindex]
  rw [hs] at h
  change entropyRaw A ≤ entropyRaw B.toBlocks₁₁ + entropyRaw B.toBlocks₂₂ +
    (B.toBlocks₂₂.trace.re + Real.negMulLog B.toBlocks₂₂.trace.re)
  linarith

private theorem entropyRaw_le_card {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : entropyRaw A ≤ A.trace.re * Fintype.card n := by
  let a := A.trace.re
  have ha : 0 ≤ a := (Complex.nonneg_iff.mp hA.trace_nonneg).1
  rcases ha.eq_or_lt with hz | ha
  · have h0 : A.trace = 0 := Complex.ext (by simpa using hz.symm)
        (by simpa using (Complex.nonneg_iff.mp hA.trace_nonneg).2.symm)
    simp [hA.trace_eq_zero_iff.mp h0, entropyRaw]
  let B := a⁻¹ • A
  have hB : B.PosSemidef := hA.smul (inv_nonneg.mpr ha.le)
  have htr : B.trace.re = 1 := by
    change (a⁻¹ • A).trace.re = 1
    rw [re_trace_smul]
    exact inv_mul_cancel₀ ha.ne'
  have he : entropyRaw B = rawEntropy B := by rw [entropyRaw_eq_raw, htr, Real.negMulLog_one, sub_zero]
  have hc : entropyRaw B ≤ Fintype.card n := by
    rw [he, raw_eq_spectral hB.isHermitian, HarlowTASI.vonNeumannEntropy, dif_pos hB.isHermitian]
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      (Real.negMulLog_le_one_sub_self (hB.eigenvalues_nonneg i)).trans
        (sub_le_self 1 (hB.eigenvalues_nonneg i))
    simpa using h
  change entropyRaw (a⁻¹ • A) ≤ _ at hc
  rw [entropyRaw_smul hA.isHermitian, inv_mul_eq_div] at hc
  rw [mul_comm]
  exact (div_le_iff₀ ha).mp hc

private theorem entropy_approx_eq {I : Type} (rho : State I) :
    stateEntropyNats rho = ⨆ u : Finset I, ENNReal.ofReal (entropyRaw (compress u rho.coefficients)) := by
  unfold stateEntropyNats extendedEntropyNats
  congr with u

private theorem entropy_approx_mono {I : Type} (rho : State I) :
    Monotone (fun u : Finset I => entropyRaw (compress u rho.coefficients)) := by
  intro s t hst
  let f : s → t := fun i => ⟨i.val, hst i.property⟩
  have hf : Function.Injective f := fun x y h => Subtype.ext (congrArg (fun z : t => z.val) h)
  have h := finiteEntropy_compress _ (compression_pos rho.density.2.1 t) f hf
  apply (ENNReal.ofReal_le_ofReal_iff (entropyRaw_nonneg (compression_pos rho.density.2.1 t))).mp
  exact h

private theorem entropy_approx_le {I : Type} (rho : State I) (hfin : stateEntropyNats rho < ⊤)
    (u : Finset I) : entropyRaw (compress u rho.coefficients) ≤ (stateEntropyNats rho).toReal := by
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ENNReal.ofReal_toReal hfin.ne, entropy_approx_eq]
  exact le_iSup (fun u => ENNReal.ofReal (entropyRaw (compress u rho.coefficients))) u

private theorem reference_tail_entropy {I : Type} (rho : State I) (hfin : stateEntropyNats rho < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset I, ∀ u : Finset I, Disjoint u s → entropyRaw (compress u rho.coefficients) < ε := by
  have h := tendsto_atTop_iSup (ENNReal.ofReal_mono.comp (entropy_approx_mono rho))
  change Tendsto (fun u : Finset I => ENNReal.ofReal (entropyRaw (compress u rho.coefficients)))
    atTop (𝓝 (⨆ u : Finset I, ENNReal.ofReal (entropyRaw (compress u rho.coefficients)))) at h
  rw [← entropy_approx_eq rho] at h
  have ht := (ENNReal.continuousAt_toReal hfin.ne).tendsto.comp h
  have ht' : Tendsto (fun u : Finset I => entropyRaw (compress u rho.coefficients)) atTop
      (𝓝 (stateEntropyNats rho).toReal) := by
    change Tendsto (fun u => (ENNReal.ofReal (entropyRaw (compress u rho.coefficients))).toReal)
      atTop (𝓝 (stateEntropyNats rho).toReal) at ht
    simpa only [ENNReal.toReal_ofReal (entropyRaw_nonneg (compression_pos rho.density.2.1 _))] using ht
  obtain ⟨s, hs⟩ := (ht'.eventually (lt_mem_nhds (show (stateEntropyNats rho).toReal - ε < _ by linarith))).exists
  refine ⟨s, fun u hdisj => ?_⟩
  have h₁ := partition_reference rho u s hdisj
  have h₂ := entropy_approx_le rho hfin (s ∪ u)
  linarith

private def mixingError (x : ℝ) : ℝ := x + Real.negMulLog x

private theorem small_mixing {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ℝ, 0 ≤ x → x ≤ δ → mixingError x < ε := by
  have h : Continuous mixingError := continuous_id.add Real.continuous_negMulLog
  obtain ⟨d, hd, hnear⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := 0)) ε hε
  refine ⟨d / 2, by positivity, fun x hx0 hxd => ?_⟩
  have hp : dist x 0 < d := by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]; linarith
  have ht := hnear hp
  rw [Real.dist_eq, show mixingError 0 = 0 by simp [mixingError], sub_zero] at ht
  exact (le_abs_self _).trans_lt ht

private theorem entropy_dominated_small {I : Type} (rho : State I) (hfin : stateEntropyNats rho < ⊤)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (u : Finset I) (A : Matrix u u ℂ),
      A.PosSemidef → (compress u rho.coefficients - A).PosSemidef → A.trace.re ≤ δ → entropyRaw A < ε := by
  obtain ⟨s, hs⟩ := reference_tail_entropy rho hfin (show 0 < ε / 3 by positivity)
  obtain ⟨d, hd, hmix⟩ := small_mixing (show 0 < ε / 3 by positivity)
  let δ := min 1 (min d ((ε / 3) / (s.card + 1 : ℝ)))
  refine ⟨δ, lt_min (by norm_num) (lt_min hd (by positivity)), fun u A hA hdom hm => ?_⟩
  let e := splitFinset u s
  let B := A.submatrix e e
  have hB : B.PosSemidef := hA.submatrix e
  have hx : B.toBlocks₁₁.PosSemidef := hB.submatrix Sum.inl
  have hy : B.toBlocks₂₂.PosSemidef := hB.submatrix Sum.inr
  have hx0 : 0 ≤ B.toBlocks₁₁.trace.re := (Complex.nonneg_iff.mp hx.trace_nonneg).1
  have hy0 : 0 ≤ B.toBlocks₂₂.trace.re := (Complex.nonneg_iff.mp hy.trace_nonneg).1
  have ht : B.toBlocks₁₁.trace.re + B.toBlocks₂₂.trace.re = A.trace.re :=
    (trace_blocks B).symm.trans (re_trace_reindex A e)
  have hm1 : A.trace.re ≤ 1 := hm.trans (min_le_left ..)
  have h := partition_bound hA hm1 e
  change entropyRaw A ≤ entropyRaw B.toBlocks₁₁ + entropyRaw B.toBlocks₂₂ +
    mixingError B.toBlocks₂₂.trace.re at h
  have hdy : (compress (u \ s) rho.coefficients - B.toBlocks₂₂).PosSemidef := by
    exact hdom.submatrix (e ∘ Sum.inr)
  have hyt := entropyRaw_mono hy (compression_pos rho.density.2.1 _) hdy
  have hye := hs (u \ s) Finset.sdiff_disjoint
  have hyε : entropyRaw B.toBlocks₂₂ < ε / 3 := hyt.trans_lt hye
  have hyδ : B.toBlocks₂₂.trace.re ≤ δ := by linarith
  have hyerr := hmix _ hy0 (hyδ.trans ((min_le_right ..).trans (min_le_left ..)))
  have hcard : (Fintype.card (u ∩ s : Finset I) : ℝ) ≤ s.card := by
    exact_mod_cast (show Fintype.card (u ∩ s : Finset I) ≤ s.card by
      rw [Fintype.card_coe]; exact Finset.card_le_card Finset.inter_subset_right)
  have hxδ : B.toBlocks₁₁.trace.re ≤ (ε / 3) / (s.card + 1 : ℝ) := by
    exact (show B.toBlocks₁₁.trace.re ≤ δ by linarith).trans
      ((min_le_right ..).trans (min_le_right ..))
  have hxe : entropyRaw B.toBlocks₁₁ ≤ ε / 3 := by
    apply (entropyRaw_le_card hx).trans
    calc
      _ ≤ B.toBlocks₁₁.trace.re * (s.card + 1 : ℝ) := by gcongr; linarith
      _ ≤ ε / 3 := (le_div_iff₀ (by positivity)).mp hxδ
  linarith

private theorem rect_trace_le_left {I J : Type} {rho : State I} {sigma : State J}
    {omega : State (I × J)} (h : omega ∈ couplingSet rho sigma) (s : Finset I) (t : Finset J) :
    (rect s t omega.coefficients).trace.re ≤ mass s rho.coefficients := by
  have hm := (Complex.nonneg_iff.mp (finite_right_dominated h s t).trace_nonneg).1
  rw [Matrix.trace_sub, Complex.sub_re, trace_traceRight, trace_compress, sub_nonneg] at hm
  exact hm

private theorem rect_trace_le_right {I J : Type} {rho : State I} {sigma : State J}
    {omega : State (I × J)} (h : omega ∈ couplingSet rho sigma) (s : Finset I) (t : Finset J) :
    (rect s t omega.coefficients).trace.re ≤ mass t sigma.coefficients := by
  have hm := (Complex.nonneg_iff.mp (finite_left_dominated h s t).trace_nonneg).1
  rw [Matrix.trace_sub, Complex.sub_re, trace_traceLeft, trace_compress, sub_nonneg] at hm
  exact hm

private theorem rect_entropy_le_sum {I J : Type} {rho : State I} {sigma : State J}
    {omega : State (I × J)} (h : omega ∈ couplingSet rho sigma) (s : Finset I) (t : Finset J) :
    entropyRaw (rect s t omega.coefficients) ≤
      entropyRaw (compress s rho.coefficients) + entropyRaw (compress t sigma.coefficients) := by
  have hpsd := rect_psd s t omega
  exact (entropyRaw_subadd hpsd).trans (add_le_add
    (entropyRaw_mono (traceRight_pos hpsd) (compression_pos rho.density.2.1 s)
      (finite_right_dominated h s t))
    (entropyRaw_mono (traceLeft_pos hpsd) (compression_pos sigma.density.2.1 t)
      (finite_left_dominated h s t)))

private theorem coupling_entropy_finite {I J : Type} {rho : State I} {sigma : State J}
    (hρ : stateEntropyNats rho < ⊤) (hσ : stateEntropyNats sigma < ⊤)
    {omega : State (I × J)} (h : omega ∈ couplingSet rho sigma) : stateEntropyNats omega < ⊤ := by
  rw [extended_eq_rectangles]
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := (stateEntropyNats rho).toReal + (stateEntropyNats sigma).toReal))
  apply iSup_le
  intro s
  apply iSup_le
  intro t
  apply ENNReal.ofReal_le_ofReal
  exact (rect_entropy_le_sum h s t).trans
    (add_le_add (entropy_approx_le rho hρ s) (entropy_approx_le sigma hσ t))

private theorem rect_split_first {I J : Type} {rho : State I} {sigma : State J}
    {omega : State (I × J)} (h : omega ∈ couplingSet rho sigma) (u s : Finset I) (t : Finset J) :
    entropyRaw (rect u t omega.coefficients) ≤
      entropyRaw (rect (u ∩ s) t omega.coefficients) + entropyRaw (rect (u \ s) t omega.coefficients) +
        mixingError (rect (u \ s) t omega.coefficients).trace.re := by
  let e : ((u ∩ s : Finset I) × t ⊕ (u \ s : Finset I) × t) ≃ u × t :=
    (Equiv.sumProdDistrib (u ∩ s : Finset I) (u \ s : Finset I) t).symm.trans
      (Equiv.prodCongr (splitFinset u s) (Equiv.refl t))
  exact partition_bound (rect_psd u t omega) ((rect_trace_le_left h u t).trans (mass_le_one rho u)) e

private theorem rect_split_second {I J : Type} {rho : State I} {sigma : State J}
    {omega : State (I × J)} (h : omega ∈ couplingSet rho sigma) (s : Finset I) (v t : Finset J) :
    entropyRaw (rect s v omega.coefficients) ≤
      entropyRaw (rect s (v ∩ t) omega.coefficients) + entropyRaw (rect s (v \ t) omega.coefficients) +
        mixingError (rect s (v \ t) omega.coefficients).trace.re := by
  let e : (s × (v ∩ t : Finset J) ⊕ s × (v \ t : Finset J)) ≃ s × v :=
    (Equiv.prodSumDistrib s (v ∩ t : Finset J) (v \ t : Finset J)).symm.trans
      (Equiv.prodCongr (Equiv.refl s) (splitFinset v t))
  exact partition_bound (rect_psd s v omega) ((rect_trace_le_right h s v).trans (mass_le_one sigma v)) e

private theorem tail_mass {I : Type} (rho : State I) (u s : Finset I) :
    mass (u \ s) rho.coefficients ≤ 1 - mass s rho.coefficients := by
  have h := mass_le_one rho (s ∪ (u \ s))
  have hd : Disjoint s (u \ s) := Finset.sdiff_disjoint.symm
  rw [mass, Finset.sum_union hd] at h
  exact le_sub_iff_add_le.mpr (by simpa only [mass, add_comm] using h)

private theorem rect_approx_le {I J : Type} {omega : State (I × J)}
    (hs : stateEntropyNats omega < ⊤) (s : Finset I) (t : Finset J) :
    entropyRaw (rect s t omega.coefficients) ≤ (stateEntropyNats omega).toReal := by
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ENNReal.ofReal_toReal hs.ne, extended_eq_rectangles]
  exact (le_iSup (fun t => finiteEntropy (rect s t omega.coefficients)) t).trans
    (le_iSup (fun s => ⨆ t, finiteEntropy (rect s t omega.coefficients)) s)

private theorem rect_approx_mono {I J : Type} (omega : State (I × J)) :
    Monotone (fun p : Finset I × Finset J => entropyRaw (rect p.1 p.2 omega.coefficients)) := by
  intro p q hpq
  let f : p.1 × p.2 → q.1 × q.2 := fun x => ⟨⟨x.1.val, hpq.1 x.1.property⟩,
    ⟨x.2.val, hpq.2 x.2.property⟩⟩
  have hf : Function.Injective f := fun a b h => Prod.ext
    (Subtype.ext (congrArg (fun x : q.1 × q.2 => x.1.val) h))
    (Subtype.ext (congrArg (fun x : q.1 × q.2 => x.2.val) h))
  apply (ENNReal.ofReal_le_ofReal_iff (entropyRaw_nonneg (rect_psd q.1 q.2 omega))).mp
  exact finiteEntropy_compress _ (rect_psd q.1 q.2 omega) f hf

private theorem entropy_uniform_rect {I J : Type} {rho : State I} {sigma : State J}
    (hρ : stateEntropyNats rho < ⊤) (hσ : stateEntropyNats sigma < ⊤) :
    TendstoUniformlyOn (fun p : Finset I × Finset J => fun omega : State (I × J) =>
      entropyRaw (rect p.1 p.2 omega.coefficients)) (fun omega => (stateEntropyNats omega).toReal)
      atTop (couplingSet rho sigma) := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  obtain ⟨a, ha, hsmallA⟩ := entropy_dominated_small rho hρ (show 0 < ε / 8 by positivity)
  obtain ⟨b, hb, hsmallB⟩ := entropy_dominated_small sigma hσ (show 0 < ε / 8 by positivity)
  obtain ⟨c, hc, hmix⟩ := small_mixing (show 0 < ε / 8 by positivity)
  let δ := min a (min b c)
  have hδ : 0 < δ := lt_min ha (lt_min hb hc)
  obtain ⟨s, hs⟩ := ((mass_tendsto rho).eventually (lt_mem_nhds (show 1 - δ < 1 by linarith))).exists
  obtain ⟨t, ht⟩ := ((mass_tendsto sigma).eventually (lt_mem_nhds (show 1 - δ < 1 by linarith))).exists
  filter_upwards [eventually_ge_atTop ((s, t) : Finset I × Finset J)] with p hp omega hω
  have hfin := coupling_entropy_finite hρ hσ hω
  have hA : δ ≤ a := min_le_left ..
  have hB : δ ≤ b := (min_le_right ..).trans (min_le_left ..)
  have hC : δ ≤ c := (min_le_right ..).trans (min_le_right ..)
  have hdrop {u : Finset I} {v : Finset J} (htr : (rect u v omega.coefficients).trace.re ≤ δ) :
      entropyRaw (rect u v omega.coefficients) + mixingError (rect u v omega.coefficients).trace.re <
        3 * (ε / 8) := by
    have hp := rect_psd u v omega
    have hR := hsmallA u _ (traceRight_pos hp) (finite_right_dominated hω u v)
      (by rw [trace_traceRight]; exact htr.trans hA)
    have hL := hsmallB v _ (traceLeft_pos hp) (finite_left_dominated hω u v)
      (by rw [trace_traceLeft]; exact htr.trans hB)
    have hE := entropyRaw_subadd hp
    have hM := hmix _ (Complex.nonneg_iff.mp hp.trace_nonneg).1 (htr.trans hC)
    linarith
  have hlarge (u : Finset I) (v : Finset J) (hu : s ⊆ u) (hv : t ⊆ v) :
      entropyRaw (rect u v omega.coefficients) ≤ entropyRaw (rect s t omega.coefficients) + 3 * ε / 4 := by
    have h1 := rect_split_first hω u s v
    rw [Finset.inter_eq_right.mpr hu] at h1
    have h2 := rect_split_second hω s v t
    rw [Finset.inter_eq_right.mpr hv] at h2
    have hd₁ := hdrop ((rect_trace_le_left hω (u \ s) v).trans ((tail_mass rho u s).trans (by linarith)))
    have hd₂ := hdrop ((rect_trace_le_right hω s (v \ t)).trans ((tail_mass sigma v t).trans (by linarith)))
    linarith
  have hlimit : (stateEntropyNats omega).toReal ≤ entropyRaw (rect s t omega.coefficients) + 3 * ε / 4 := by
    have hnonneg : 0 ≤ entropyRaw (rect s t omega.coefficients) + 3 * ε / 4 := by
      have := entropyRaw_nonneg (rect_psd s t omega)
      positivity
    apply (ENNReal.ofReal_le_ofReal_iff hnonneg).mp
    rw [ENNReal.ofReal_toReal hfin.ne, extended_eq_rectangles]
    apply iSup_le
    intro u
    apply iSup_le
    intro v
    apply ENNReal.ofReal_le_ofReal
    have hmon := rect_approx_mono omega (a := (u, v)) (b := (u ∪ s, v ∪ t))
      (show (u, v) ≤ (u ∪ s, v ∪ t) from ⟨Finset.subset_union_left, Finset.subset_union_left⟩)
    exact hmon.trans (hlarge _ _ Finset.subset_union_right Finset.subset_union_right)
  have hg := rect_approx_le hfin p.1 p.2
  have hm := rect_approx_mono omega hp
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hg)]
  linarith

private theorem rect_approx_continuous {I J : Type} (s : Finset I) (t : Finset J) :
    Continuous (fun omega : State (I × J) => entropyRaw (rect s t omega.coefficients)) := by
  let f (omega : State (I × J)) : Matrix (s × t) (s × t) ℂ := rect s t omega.coefficients
  let g (omega : State (I × J)) : ℝ≥0∞ := finiteEntropy (f omega)
  have hg (omega : State (I × J)) : (g omega).toReal = entropyRaw (f omega) :=
    entropy_toReal (rect_psd s t omega)
  have hc : Continuous f := continuous_matrix fun i j =>
    stateCoefficients_continuous (i.1.val, i.2.val) (j.1.val, j.2.val)
  rw [continuous_iff_continuousAt]
  intro omega
  have hpos (tau : State (I × J)) : (f tau).PosSemidef := rect_psd s t tau
  have hf₁ := finiteEntropy_tendsto (Eventually.of_forall hpos) (hc.continuousAt (x := omega))
  let g₁ (tau : State (I × J)) : ℝ≥0∞ :=
    QAlgorithms.Papers.Independent.Frontier18.P01.finiteEntropy (f tau)
  have hg₁ : g₁ = g := funext fun tau => (finiteEntropy_eq (hpos tau)).symm
  change Tendsto g₁ (𝓝 omega) (𝓝 (g₁ omega)) at hf₁
  rw [hg₁] at hf₁
  have ht : g omega ≠ ⊤ := ENNReal.ofReal_ne_top
  have h : Tendsto (fun tau => (g tau).toReal) (𝓝 omega) (𝓝 (g omega).toReal) :=
    (ENNReal.continuousAt_toReal ht).tendsto.comp hf₁
  change Tendsto (fun tau => entropyRaw (f tau)) (𝓝 omega) (𝓝 (entropyRaw (f omega)))
  rw [← hg omega]
  exact h.congr hg

/-- Finite marginal entropies give uniform approximation by the entropies of
finite rectangular compressions. -/
theorem continuous_on_coupling {I J : Type} (rho : State I) (sigma : State J)
    (hρ : stateEntropyNats rho < ⊤) (hσ : stateEntropyNats sigma < ⊤) :
    FiniteContinuousOn stateEntropyNats (couplingSet rho sigma) := by
  have hfin (omega : State (I × J)) (hω : omega ∈ couplingSet rho sigma) :
      stateEntropyNats omega < ⊤ := coupling_entropy_finite hρ hσ hω
  refine ⟨hfin, ?_⟩
  have hcont (p : Finset I × Finset J) : ContinuousOn
      (fun omega => entropyRaw (rect p.1 p.2 omega.coefficients)) (couplingSet rho sigma) :=
    (rect_approx_continuous p.1 p.2).continuousOn
  have hC : ContinuousOn (fun omega => (stateEntropyNats omega).toReal) (couplingSet rho sigma) :=
    (entropy_uniform_rect hρ hσ).continuousOn (Eventually.of_forall hcont).frequently
  refine (ENNReal.continuous_ofReal.comp_continuousOn hC).congr fun omega hω => ?_
  exact (ENNReal.ofReal_toReal (hfin omega hω).ne).symm

theorem marginals_finite {I J : Type} (rho : State I) (sigma : State J)
    (h : FiniteContinuousOn stateEntropyNats (couplingSet rho sigma)) :
    stateEntropyNats rho < ⊤ ∧ stateEntropyNats sigma < ⊤ :=
  entropy_finite_of_product rho sigma (h.1 _ (product_mem_coupling rho sigma))

end FixedMarginalsEntropy

theorem solution {I J : Type}
    [Countable I] [Countable J] [Nonempty I] [Nonempty J]
    (rho : State I) (sigma : State J) :
    FiniteContinuousOn stateEntropyNats (couplingSet rho sigma) ↔
      stateEntropyNats rho < ⊤ ∧ stateEntropyNats sigma < ⊤ := by
  constructor
  · exact FixedMarginalsEntropy.marginals_finite rho sigma
  · rintro ⟨hρ, hσ⟩
    exact FixedMarginalsEntropy.continuous_on_coupling rho sigma hρ hσ

end
