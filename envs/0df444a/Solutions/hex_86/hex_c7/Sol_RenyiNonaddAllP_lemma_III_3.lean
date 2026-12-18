-- Prove2me | solution 1 for RenyiNonaddAllP.lemma_III_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:00:35.466883+00:00
-- url     : https://prove2.me/submissions/28029751-290c-4c64-b001-5a3451378756

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate

open Matrix

namespace C3Aux

variable {k : ℕ}

/-- spectral representation -/
lemma herm_rep {X : Matrix (Fin k) (Fin k) ℂ} (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) *
      diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star (hX.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) := by
  conv_lhs => rw [hX.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rfl

lemma unitary_star_mul {U : Matrix (Fin k) (Fin k) ℂ} (hU : U ∈ unitaryGroup (Fin k) ℂ) :
    star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU

lemma unitary_mul_star {U : Matrix (Fin k) (Fin k) ℂ} (hU : U ∈ unitaryGroup (Fin k) ℂ) :
    U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU

lemma roots_rep {U : Matrix (Fin k) (Fin k) ℂ} (hU : U ∈ unitaryGroup (Fin k) ℂ) (d : Fin k → ℝ) :
    (U * diagonal (fun i => ((d i : ℝ) : ℂ)) * star U).charpoly.roots =
      Finset.univ.val.map (fun i => ((d i : ℝ) : ℂ)) := by
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, unitary_star_mul hU, one_mul,
    Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod]
  have : (Finset.univ.val.map fun i => Polynomial.X - Polynomial.C (((d i : ℝ) : ℂ))) =
      ((Finset.univ.val.map fun i => ((d i : ℝ) : ℂ)).map fun a => Polynomial.X - Polynomial.C a) := by
    rw [Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]

lemma sum_eig_eq {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.IsHermitian)
    {U : Matrix (Fin k) (Fin k) ℂ} (hU : U ∈ unitaryGroup (Fin k) ℂ) (d : Fin k → ℝ)
    (hrep : A = U * diagonal (fun i => ((d i : ℝ) : ℂ)) * star U) (g : ℝ → ℝ) :
    ∑ i, g (hA.eigenvalues i) = ∑ i, g (d i) := by
  have h1 := hA.roots_charpoly_eq_eigenvalues
  have h0 : A.charpoly.roots = Finset.univ.val.map (fun i => ((d i : ℝ) : ℂ)) := by
    rw [hrep]; exact roots_rep hU d
  have h01 := h1.symm.trans h0
  have h2 := congrArg (Multiset.map (fun z : ℂ => g z.re)) h01
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at h2
  have e1 : ∑ i, g (hA.eigenvalues i) = (Finset.univ.val.map fun i => g (hA.eigenvalues i)).sum := rfl
  have e2 : ∑ i, g (d i) = (Finset.univ.val.map fun i => g (d i)).sum := rfl
  rw [e1, e2]
  have h3 : (Finset.univ.val.map fun i => g (hA.eigenvalues i)) =
      (Finset.univ.val.map fun i => g (d i)) := by
    convert h2 using 2 <;> first | rfl | simp
  rw [h3]

lemma trace_rep {U : Matrix (Fin k) (Fin k) ℂ} (hU : U ∈ unitaryGroup (Fin k) ℂ) (d : Fin k → ℂ) :
    (U * diagonal d * star U).trace = ∑ i, d i := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, unitary_star_mul hU, one_mul, Matrix.trace_diagonal]

lemma traceNorm_herm {X : Matrix (Fin k) (Fin k) ℂ} (hX : X.IsHermitian) :
    SuperaddPerm.traceNorm X = ∑ i, |hX.eigenvalues i| := by
  have hXX : (X * X).IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_mul, hX.eq]
  unfold SuperaddPerm.traceNorm SuperaddPerm.msqrt SuperaddPerm.hermFun
  rw [hX.eq, dif_pos hXX]
  have htr : (hXX.cfc Real.sqrt).trace = ∑ i, ((Real.sqrt (hXX.eigenvalues i) : ℝ) : ℂ) := by
    unfold Matrix.IsHermitian.cfc
    rw [Unitary.conjStarAlgAut_apply, trace_rep (hXX.eigenvectorUnitary).2]
    rfl
  rw [htr]
  rw [show (∑ i, ((Real.sqrt (hXX.eigenvalues i) : ℝ) : ℂ)).re = ∑ i, Real.sqrt (hXX.eigenvalues i) by
    simp [Complex.re_sum]]
  -- X * X = U diag(d^2) U*
  set U := (hX.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)
  have hU : U ∈ unitaryGroup (Fin k) ℂ := (hX.eigenvectorUnitary).2
  have hrep : X * X = U * diagonal (fun i => (((hX.eigenvalues i) ^ 2 : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [herm_rep hX]
    have : U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U *
        (U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U) =
        U * (diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * (star U * U) *
          diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ))) * star U := by
      simp only [Matrix.mul_assoc]
    have hd : diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) *
        diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) =
        diagonal (fun i => (((hX.eigenvalues i) ^ 2 : ℝ) : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; push_cast; ring
    rw [this, unitary_star_mul hU, Matrix.mul_one, hd]
  rw [sum_eig_eq hXX hU _ hrep Real.sqrt]
  congr 1; funext i
  exact Real.sqrt_sq_eq_abs _

lemma traceNorm_rep {U : Matrix (Fin k) (Fin k) ℂ} (hU : U ∈ unitaryGroup (Fin k) ℂ) (d : Fin k → ℝ) :
    SuperaddPerm.traceNorm (U * diagonal (fun i => ((d i : ℝ) : ℂ)) * star U) = ∑ i, |d i| := by
  have hD : (diagonal (fun i => ((d i : ℝ) : ℂ))).IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.diagonal_conjTranspose]; congr 1; funext i; simp
  have hH : (U * diagonal (fun i => ((d i : ℝ) : ℂ)) * star U).IsHermitian := by
    have := Matrix.isHermitian_mul_mul_conjTranspose U hD
    rwa [← Matrix.star_eq_conjTranspose] at this
  rw [traceNorm_herm hH, sum_eig_eq hH hU d rfl]


lemma opNorm_def (A : Matrix (Fin k) (Fin k) ℂ) :
    SuperaddPerm.opNorm A = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ := rfl

/-- `‖U‖ ≤ 1` for unitary `U` (as an operator). -/
lemma norm_unitary_le {U : Matrix (Fin k) (Fin k) ℂ} (hU : U ∈ unitaryGroup (Fin k) ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) with h | h
  · rw [Subsingleton.elim (Matrix.toEuclideanCLM (𝕜 := ℂ) U) 0, norm_zero]; exact zero_le_one
  · have hmem : Matrix.toEuclideanCLM (𝕜 := ℂ) U ∈ unitary (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) := by
      rw [Unitary.mem_iff]
      constructor
      · rw [← map_star, ← map_mul, unitary_star_mul hU, map_one]
      · rw [← map_star, ← map_mul, unitary_mul_star hU, map_one]
    rw [CStarRing.norm_of_mem_unitary hmem]

lemma norm_diag_le (s : Fin k → ℂ) (M : ℝ) (hM : 0 ≤ M) (hs : ∀ i, ‖s i‖ ≤ M) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (diagonal s)‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  have hx : x = WithLp.toLp 2 (WithLp.ofLp x) := rfl
  rw [hx, Matrix.toEuclideanCLM_toLp, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [PiLp.toLp_apply, Matrix.mulVec_diagonal]
  rw [← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg M)]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul, mul_pow]
  have h1 : ‖s i‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hs i) 2
  have h2 : 0 ≤ ‖(WithLp.ofLp x) i‖ ^ 2 := sq_nonneg _
  nlinarith

lemma opNorm_rep_le {U : Matrix (Fin k) (Fin k) ℂ} (hU : U ∈ unitaryGroup (Fin k) ℂ)
    (s : Fin k → ℂ) (M : ℝ) (hM : 0 ≤ M) (hs : ∀ i, ‖s i‖ ≤ M) :
    SuperaddPerm.opNorm (U * diagonal s * star U) ≤ M := by
  rw [opNorm_def, map_mul, map_mul, map_star]
  have h1 := norm_unitary_le hU
  have h2 := norm_diag_le s M hM hs
  have h3 : ‖star (Matrix.toEuclideanCLM (𝕜 := ℂ) U)‖ ≤ 1 := by
    rw [← map_star]; exact norm_unitary_le (Unitary.star_mem hU)
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U * Matrix.toEuclideanCLM (𝕜 := ℂ) (diagonal s) *
        star (Matrix.toEuclideanCLM (𝕜 := ℂ) U)‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U * Matrix.toEuclideanCLM (𝕜 := ℂ) (diagonal s)‖ *
        ‖star (Matrix.toEuclideanCLM (𝕜 := ℂ) U)‖ := norm_mul_le _ _
    _ ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (diagonal s)‖) * 1 := by
        apply mul_le_mul (norm_mul_le _ _) h3 (norm_nonneg _) (by positivity)
    _ ≤ (1 * M) * 1 := by
        apply mul_le_mul_of_nonneg_right _ zero_le_one
        exact mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = M := by ring

/-- `|⟨u, H u⟩| ≤ ‖H‖` for a unit vector. -/
lemma quad_le (H : Matrix (Fin k) (Fin k) ℂ) (u : Fin k → ℂ) (hu : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin k))‖ = 1) :
    ‖star u ⬝ᵥ (H *ᵥ u)‖ ≤ SuperaddPerm.opNorm H := by
  rw [opNorm_def]
  set x : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 u
  have hin : inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) H x) = star u ⬝ᵥ (H *ᵥ u) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanCLM_toLp, dotProduct_comm]
  rw [← hin]
  calc ‖inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) H x)‖
      ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) H‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H‖ := by rw [hu]; ring

lemma col_norm {U : Matrix (Fin k) (Fin k) ℂ} (hU : U ∈ unitaryGroup (Fin k) ℂ) (i : Fin k) :
    ‖(WithLp.toLp 2 (fun a => U a i) : EuclideanSpace ℂ (Fin k))‖ = 1 := by
  have h := congrFun (congrFun (unitary_star_mul hU) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [EuclideanSpace.norm_eq]
  simp only [PiLp.toLp_apply]
  have : ∑ a, ‖U a i‖ ^ 2 = 1 := by
    have h2 : ∑ a, ((‖U a i‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h]; congr 1; funext a
      rw [Matrix.star_apply, Complex.star_def, Complex.conj_mul']; push_cast; ring
    exact_mod_cast h2
  rw [this, Real.sqrt_one]


lemma rep_mul_rep {U : Matrix (Fin k) (Fin k) ℂ} (hU : U ∈ unitaryGroup (Fin k) ℂ) (a b : Fin k → ℂ) :
    (U * diagonal a * star U) * (U * diagonal b * star U) = U * diagonal (fun i => a i * b i) * star U := by
  have : (U * diagonal a * star U) * (U * diagonal b * star U) =
      U * (diagonal a * (star U * U) * diagonal b) * star U := by simp only [Matrix.mul_assoc]
  rw [this, unitary_star_mul hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]

lemma rep_herm {U : Matrix (Fin k) (Fin k) ℂ} (d : Fin k → ℝ) :
    (U * diagonal (fun i => ((d i : ℝ) : ℂ)) * star U).IsHermitian := by
  have hD : (diagonal (fun i => ((d i : ℝ) : ℂ))).IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.diagonal_conjTranspose]; congr 1; funext i; simp
  have := Matrix.isHermitian_mul_mul_conjTranspose U hD
  rwa [← Matrix.star_eq_conjTranspose] at this

lemma conj_entry (U H : Matrix (Fin k) (Fin k) ℂ) (i : Fin k) :
    (star U * H * U) i i = star (fun a => U a i) ⬝ᵥ (H *ᵥ (fun a => U a i)) := by
  simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.star_apply, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

/-- F1 -/
lemma re_trace_le {H X : Matrix (Fin k) (Fin k) ℂ} (hH : SuperaddPerm.opNorm H ≤ 1)
    (hX : X.IsHermitian) : (H * X).trace.re ≤ SuperaddPerm.traceNorm X := by
  set U := (hX.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) with hUdef
  have hU : U ∈ unitaryGroup (Fin k) ℂ := hX.eigenvectorUnitary.2
  rw [traceNorm_herm hX]
  have hrep := herm_rep hX
  have htr : (H * X).trace = ∑ i, (star U * H * U) i i * ((hX.eigenvalues i : ℝ) : ℂ) := by
    conv_lhs => rw [hrep]
    rw [show H * (U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U) =
      (H * U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ))) * star U by
        simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    rw [show star U * (H * U * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ))) =
      (star U * H * U) * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) by
        simp only [Matrix.mul_assoc]]
    simp [Matrix.trace, Matrix.mul_diagonal]
  rw [htr, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  have hq : ‖(star U * H * U) i i‖ ≤ 1 := by
    rw [conj_entry]; exact (quad_le H _ (col_norm hU i)).trans hH
  have : ((star U * H * U) i i * ((hX.eigenvalues i : ℝ) : ℂ)).re =
      ((star U * H * U) i i).re * hX.eigenvalues i := by simp
  rw [this]
  have h1 : ((star U * H * U) i i).re ≤ 1 := (Complex.re_le_norm _).trans hq
  have h2 : -1 ≤ ((star U * H * U) i i).re := by
    have := Complex.abs_re_le_norm ((star U * H * U) i i)
    have := abs_le.mp (this.trans hq); linarith [this.1]
  rcases le_total 0 (hX.eigenvalues i) with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_nonpos h]; nlinarith

/-- F1' -/
lemma exists_H {X : Matrix (Fin k) (Fin k) ℂ} (hX : X.IsHermitian) :
    ∃ H ∈ RenyiNonaddAllP.opBall k, (H * X).trace.re = SuperaddPerm.traceNorm X := by
  set U := (hX.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) with hUdef
  have hU : U ∈ unitaryGroup (Fin k) ℂ := hX.eigenvectorUnitary.2
  set sg : Fin k → ℝ := fun i => if 0 ≤ hX.eigenvalues i then 1 else -1 with hsg
  refine ⟨U * diagonal (fun i => ((sg i : ℝ) : ℂ)) * star U, ⟨rep_herm sg, ?_⟩, ?_⟩
  · apply opNorm_rep_le hU _ 1 zero_le_one
    intro i; simp only [hsg]; split_ifs <;> simp
  · rw [traceNorm_herm hX]
    conv_lhs => rw [herm_rep hX]
    rw [rep_mul_rep hU, trace_rep hU, Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    simp only [hsg]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · push Not at h; simp [abs_of_neg h]

/-- F2 -/
lemma exists_Y {G : Matrix (Fin k) (Fin k) ℂ} (hG : G.IsHermitian) :
    ∃ Y : Matrix (Fin k) (Fin k) ℂ, Y.IsHermitian ∧ SuperaddPerm.traceNorm Y ≤ 1 ∧
      SuperaddPerm.opNorm G ≤ (G * Y).trace.re := by
  set U := (hG.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) with hUdef
  have hU : U ∈ unitaryGroup (Fin k) ℂ := hG.eigenvectorUnitary.2
  rcases isEmpty_or_nonempty (Fin k) with hk | hk
  · refine ⟨0, Matrix.isHermitian_zero, ?_, ?_⟩
    · rw [traceNorm_herm Matrix.isHermitian_zero]; simp
    · rw [opNorm_def]
      have : Matrix.toEuclideanCLM (𝕜 := ℂ) G = 0 := by
        ext x i; exact (hk.false i).elim
      rw [this]; simp
  · obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |hG.eigenvalues i|)
      Finset.univ_nonempty
    set sj : ℝ := if 0 ≤ hG.eigenvalues j then 1 else -1 with hsj
    set e : Fin k → ℝ := fun i => if i = j then sj else 0 with he
    refine ⟨U * diagonal (fun i => ((e i : ℝ) : ℂ)) * star U, rep_herm e, ?_, ?_⟩
    · rw [traceNorm_rep hU e]
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [he, hb]) (by simp)]
      simp only [he, if_pos rfl, hsj]; split_ifs <;> simp
    · have hrep := herm_rep hG
      have hop : SuperaddPerm.opNorm G ≤ |hG.eigenvalues j| := by
        have := opNorm_rep_le hU (fun i => ((hG.eigenvalues i : ℝ) : ℂ)) _ (abs_nonneg (hG.eigenvalues j))
          (fun i => by simp only [Complex.norm_real, Real.norm_eq_abs]; exact hj i (Finset.mem_univ i))
        rwa [← hrep] at this
      refine hop.trans (le_of_eq ?_)
      conv_rhs => rw [hrep]
      rw [rep_mul_rep hU, trace_rep hU, Complex.re_sum]
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [he, hb]) (by simp)]
      simp only [he, if_pos rfl, hsj]
      split_ifs with h
      · simp [abs_of_nonneg h]
      · push Not at h; simp [abs_of_neg h]


lemma traceNorm_le_iff {X : Matrix (Fin k) (Fin k) ℂ} (hX : X.IsHermitian) (r : ℝ) :
    SuperaddPerm.traceNorm X ≤ r ↔ ∀ H ∈ RenyiNonaddAllP.opBall k, (H * X).trace.re ≤ r := by
  constructor
  · intro h H hH; exact (re_trace_le hH.2 hX).trans h
  · intro h
    obtain ⟨H, hH, heq⟩ := exists_H hX
    rw [← heq]; exact h H hH

lemma traceNorm_nonneg {X : Matrix (Fin k) (Fin k) ℂ} (hX : X.IsHermitian) :
    0 ≤ SuperaddPerm.traceNorm X := by
  rw [traceNorm_herm hX]; exact Finset.sum_nonneg (fun i _ => abs_nonneg _)

lemma rep_entry (U : Matrix (Fin k) (Fin k) ℂ) (d : Fin k → ℂ) (i j : Fin k) :
    (U * diagonal d * star U) i j = ∑ l, U i l * d l * star (U j l) := by
  rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, Matrix.star_apply]

lemma entry_le_traceNorm {X : Matrix (Fin k) (Fin k) ℂ} (hX : X.IsHermitian) (i j : Fin k) :
    ‖X i j‖ ≤ SuperaddPerm.traceNorm X := by
  set U := (hX.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) with hUdef
  have hU : U ∈ unitaryGroup (Fin k) ℂ := hX.eigenvectorUnitary.2
  rw [traceNorm_herm hX]
  have hrep := herm_rep hX
  have hentry : X i j = ∑ l, U i l * ((hX.eigenvalues l : ℝ) : ℂ) * star (U j l) := by
    conv_lhs => rw [hrep]
    exact rep_entry U _ i j
  rw [hentry]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _ => ?_))
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  have h1 := entry_norm_bound_of_unitary hU i l
  have h2 := entry_norm_bound_of_unitary hU j l
  have h3 := abs_nonneg (hX.eigenvalues l)
  calc ‖U i l‖ * |hX.eigenvalues l| * ‖U j l‖ ≤ 1 * |hX.eigenvalues l| * 1 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right h1 h3) h2 (norm_nonneg _) (by positivity)
    _ = |hX.eigenvalues l| := by ring

lemma traceNorm_le_sq {X : Matrix (Fin k) (Fin k) ℂ} (hX : X.IsHermitian) :
    SuperaddPerm.traceNorm X ≤ ((X * X).trace.re + k) / 2 := by
  set U := (hX.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) with hUdef
  have hU : U ∈ unitaryGroup (Fin k) ℂ := hX.eigenvectorUnitary.2
  rw [traceNorm_herm hX]
  have hrep := herm_rep hX
  have htr : (X * X).trace.re = ∑ i, (hX.eigenvalues i) ^ 2 := by
    conv_lhs => rw [hrep]
    rw [rep_mul_rep hU, trace_rep hU, Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _; simp [sq]
  rw [htr]
  have : ∑ i, |hX.eigenvalues i| ≤ ∑ i, ((hX.eigenvalues i) ^ 2 + 1) / 2 := by
    apply Finset.sum_le_sum; intro i _
    nlinarith [sq_nonneg (|hX.eigenvalues i| - 1), sq_abs (hX.eigenvalues i)]
  refine this.trans (le_of_eq ?_)
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  simp

def tball (k : ℕ) (r : ℝ) : Set (Matrix (Fin k) (Fin k) ℂ) :=
  {Y | Y.IsHermitian ∧ SuperaddPerm.traceNorm Y ≤ r}

lemma cont_tr (H : Matrix (Fin k) (Fin k) ℂ) :
    Continuous (fun X : Matrix (Fin k) (Fin k) ℂ => (H * X).trace.re) :=
  Complex.continuous_re.comp ((continuous_const.matrix_mul continuous_id).matrix_trace)

lemma tball_compact (r : ℝ) : IsCompact (tball k r) := by
  have hsub : tball k r ⊆ Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Metric.closedBall (0:ℂ) r)) := by
    intro Y hY i _ j _
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact (entry_le_traceNorm hY.1 i j).trans hY.2
  apply IsCompact.of_isClosed_subset (isCompact_univ_pi (fun _ => isCompact_univ_pi
    (fun _ => isCompact_closedBall _ _))) _ hsub
  have heq : tball k r = {Y | Yᴴ = Y} ∩ ⋂ H ∈ RenyiNonaddAllP.opBall k, {Y | (H * Y).trace.re ≤ r} := by
    ext Y
    simp only [tball, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (traceNorm_le_iff h1 r).mp h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (traceNorm_le_iff h1 r).mpr h2⟩
  rw [heq]
  apply IsClosed.inter
  · exact isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id
  · exact isClosed_biInter (fun H _ => isClosed_le (cont_tr H) continuous_const)

lemma tball_convex (r : ℝ) : Convex ℝ (tball k r) := by
  intro Y1 h1 Y2 h2 a b ha hb hab
  have hH : (a • Y1 + b • Y2).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, h1.1.eq, h2.1.eq]
    simp
  refine ⟨hH, (traceNorm_le_iff hH r).mpr (fun H hHb => ?_)⟩
  have e : (H * (a • Y1 + b • Y2)).trace.re = a * (H * Y1).trace.re + b * (H * Y2).trace.re := by
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, Complex.add_re]
    simp
  rw [e]
  have h3 := (traceNorm_le_iff h1.1 r).mp h1.2 H hHb
  have h4 := (traceNorm_le_iff h2.1 r).mp h2.2 H hHb
  have h5 := mul_le_mul_of_nonneg_left h3 ha
  have h6 := mul_le_mul_of_nonneg_left h4 hb
  have h7 : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
  linarith

/-- representation of a continuous ℂ-linear functional on Hermitian matrices -/
lemma rep_functional (f : StrongDual ℂ (Fin k → Fin k → ℂ)) :
    ∃ G : Matrix (Fin k) (Fin k) ℂ, G.IsHermitian ∧ ∀ X : Matrix (Fin k) (Fin k) ℂ, X.IsHermitian →
      RCLike.re (f X) = (G * X).trace.re := by
  let f' : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X => f X
      map_add' := fun X Y => f.map_add X Y
      map_smul' := fun c X => f.map_smul c X }
  let A : Matrix (Fin k) (Fin k) ℂ := fun j i => f' (Matrix.single i j 1)
  have hfA : ∀ X : Matrix (Fin k) (Fin k) ℂ, f X = (A * X).trace := by
    intro X
    have h1 : f X = f' X := rfl
    rw [h1]
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    rw [map_sum]
    simp only [map_sum]
    have hs : ∀ i j, f' (Matrix.single i j (X i j)) = X i j * f' (Matrix.single i j 1) := by
      intro i j
      rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1:ℂ) by
        rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
    simp only [hs]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, A]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  refine ⟨(1/2 : ℂ) • (A + Aᴴ), ?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    rw [add_comm]; congr 1; simp
  · intro X hX
    rw [hfA X]
    have h2 : (Aᴴ * X).trace = star ((A * X).trace) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, Matrix.trace_mul_comm]
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, h2]
    simp only [RCLike.re_to_complex, smul_eq_mul, Complex.mul_re, Complex.add_re, Complex.star_def,
      Complex.conj_re, Complex.add_im, Complex.conj_im]
    norm_num
    ring


lemma traceNorm_neg' {X : Matrix (Fin k) (Fin k) ℂ} (hX : X.IsHermitian) :
    SuperaddPerm.traceNorm (-X) = SuperaddPerm.traceNorm X := by
  set U := (hX.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) with hUdef
  have hU : U ∈ unitaryGroup (Fin k) ℂ := hX.eigenvectorUnitary.2
  have hrep := herm_rep hX
  have hneg : -X = U * diagonal (fun i => ((-(hX.eigenvalues i) : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hrep]
    rw [show diagonal (fun i => ((-(hX.eigenvalues i) : ℝ) : ℂ)) =
      -diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) by
        ext i j; by_cases h : i = j <;> simp [Matrix.diagonal_apply, h]]
    rw [Matrix.mul_neg, Matrix.neg_mul]
  rw [hneg, traceNorm_rep hU, traceNorm_herm hX]
  simp

lemma herm_sub {X Y : Matrix (Fin k) (Fin k) ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (X - Y).IsHermitian := hX.sub hY

lemma supp_bdd {S : Set (Matrix (Fin k) (Fin k) ℂ)} (hS : IsCompact S) (H : Matrix (Fin k) (Fin k) ℂ) :
    BddAbove ((fun ρ => (H * ρ).trace.re) '' S) := (hS.image (cont_tr H)).bddAbove

lemma supp_ge {S : Set (Matrix (Fin k) (Fin k) ℂ)} (hS : IsCompact S) {ρ : Matrix (Fin k) (Fin k) ℂ}
    (hρ : ρ ∈ S) (H : Matrix (Fin k) (Fin k) ℂ) :
    (H * ρ).trace.re ≤ SuperaddPerm.supportFn S H := le_csSup (supp_bdd hS H) ⟨ρ, hρ, rfl⟩

lemma supp_le {S : Set (Matrix (Fin k) (Fin k) ℂ)} (hSn : S.Nonempty) (H : Matrix (Fin k) (Fin k) ℂ)
    (c : ℝ) (h : ∀ ρ ∈ S, (H * ρ).trace.re ≤ c) : SuperaddPerm.supportFn S H ≤ c := by
  apply csSup_le (hSn.image _)
  rintro _ ⟨ρ, hρ, rfl⟩; exact h ρ hρ

noncomputable def dfun (T : Set (Matrix (Fin k) (Fin k) ℂ)) (ρ : Matrix (Fin k) (Fin k) ℂ) : ℝ :=
  sInf ((fun σ => SuperaddPerm.traceNorm (ρ - σ)) '' T)

lemma dfun_le {S T : Set (Matrix (Fin k) (Fin k) ℂ)} (hSh : ∀ X ∈ S, X.IsHermitian)
    (hTh : ∀ X ∈ T, X.IsHermitian) {ρ σ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ ∈ S) (hσ : σ ∈ T) :
    dfun T ρ ≤ SuperaddPerm.traceNorm (ρ - σ) := by
  apply csInf_le
  · refine ⟨0, ?_⟩; rintro _ ⟨σ', hσ', rfl⟩
    exact traceNorm_nonneg ((hSh ρ hρ).sub (hTh σ' hσ'))
  · exact ⟨σ, hσ, rfl⟩

lemma dfun_bdd {S T : Set (Matrix (Fin k) (Fin k) ℂ)} (hSc : IsCompact S)
    (hSh : ∀ X ∈ S, X.IsHermitian) (hTh : ∀ X ∈ T, X.IsHermitian) (hTn : T.Nonempty) :
    BddAbove ((fun ρ => dfun T ρ) '' S) := by
  obtain ⟨σ0, hσ0⟩ := hTn
  have hc : Continuous (fun ρ : Matrix (Fin k) (Fin k) ℂ =>
      (((ρ - σ0) * (ρ - σ0)).trace.re + k) / 2) := by
    have : Continuous (fun ρ : Matrix (Fin k) (Fin k) ℂ => ((ρ - σ0) * (ρ - σ0)).trace.re) :=
      Complex.continuous_re.comp (((continuous_id.sub continuous_const).matrix_mul
        (continuous_id.sub continuous_const)).matrix_trace)
    exact (this.add continuous_const).div_const 2
  obtain ⟨B, hB⟩ := (hSc.image hc).bddAbove
  refine ⟨B, ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  have h1 := dfun_le hSh hTh hρ hσ0
  have h2 := traceNorm_le_sq ((hSh ρ hρ).sub (hTh σ0 hσ0))
  have h3 := hB ⟨ρ, hρ, rfl⟩
  simp only at h3
  linarith

lemma D2 {S T : Set (Matrix (Fin k) (Fin k) ℂ)} (hSc : IsCompact S) (hTc : IsCompact T)
    (hSh : ∀ X ∈ S, X.IsHermitian) (hTh : ∀ X ∈ T, X.IsHermitian) (hSn : S.Nonempty)
    (hTn : T.Nonempty) {H : Matrix (Fin k) (Fin k) ℂ} (hH : H ∈ RenyiNonaddAllP.opBall k) :
    SuperaddPerm.supportFn S H - SuperaddPerm.supportFn T H ≤
      sSup ((fun ρ => dfun T ρ) '' S) := by
  have key : ∀ ρ ∈ S, (H * ρ).trace.re ≤ sSup ((fun ρ => dfun T ρ) '' S) +
      SuperaddPerm.supportFn T H := by
    intro ρ hρ
    have h1 : (H * ρ).trace.re - SuperaddPerm.supportFn T H ≤ dfun T ρ := by
      apply le_csInf (hTn.image _)
      rintro _ ⟨σ, hσ, rfl⟩
      have h2 := supp_ge hTc hσ H
      have h3 := re_trace_le hH.2 ((hSh ρ hρ).sub (hTh σ hσ))
      have e : (H * (ρ - σ)).trace.re = (H * ρ).trace.re - (H * σ).trace.re := by
        rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      linarith
    have h4 : dfun T ρ ≤ sSup ((fun ρ => dfun T ρ) '' S) :=
      le_csSup (dfun_bdd hSc hSh hTh hTn) ⟨ρ, hρ, rfl⟩
    linarith
  have := supp_le hSn H _ key
  linarith


open scoped Pointwise in
lemma D1 {S T : Set (Matrix (Fin k) (Fin k) ℂ)} (hSc : IsCompact S) (hTc : IsCompact T)
    (hSh : ∀ X ∈ S, X.IsHermitian) (hTh : ∀ X ∈ T, X.IsHermitian) (hTv : Convex ℝ T)
    (hTn : T.Nonempty) (Sval : ℝ) (hS0 : 0 ≤ Sval)
    (hb : ∀ H ∈ RenyiNonaddAllP.opBall k,
      SuperaddPerm.supportFn S H - SuperaddPerm.supportFn T H ≤ Sval)
    {ρ : Matrix (Fin k) (Fin k) ℂ} (hρ : ρ ∈ S) : dfun T ρ ≤ Sval := by
  by_contra hcon
  push Not at hcon
  set d := dfun T ρ with hd
  set r := (Sval + d) / 2 with hr
  have hr1 : Sval < r := by rw [hr]; linarith
  have hr2 : r < d := by rw [hr]; linarith
  have hr0 : 0 < r := by linarith
  have hfar : ∀ σ ∈ T, r < SuperaddPerm.traceNorm (ρ - σ) := fun σ hσ =>
    lt_of_lt_of_le hr2 (dfun_le hSh hTh hρ hσ)
  have hAconv : Convex ℝ (T + tball k r) := hTv.add (tball_convex r)
  have hAclosed : IsClosed (T + tball k r) := (hTc.add (tball_compact r)).isClosed
  have hρA : ρ ∉ T + tball k r := by
    rintro ⟨σ, hσ, Y, hY, hsum⟩
    have heq : ρ - σ = Y := by rw [← hsum, add_sub_cancel_left]
    have h1 := hfar σ hσ
    rw [heq] at h1
    linarith [hY.2]
  have hsepA : ∀ (A : Set (Matrix (Fin k) (Fin k) ℂ)), Convex ℝ A → IsClosed A → ρ ∉ A →
      ∃ (f : StrongDual ℂ (Fin k → Fin k → ℂ)) (u : ℝ), RCLike.re (f ρ) < u ∧
        ∀ b ∈ A, u < RCLike.re (f b) := fun A h1 h2 h3 =>
    RCLike.geometric_hahn_banach_point_closed (E := Fin k → Fin k → ℂ) h1 h2 h3
  obtain ⟨f, u, hfρ, hfA⟩ := hsepA _ hAconv hAclosed hρA
  obtain ⟨G, hG, hGf⟩ := rep_functional f
  obtain ⟨Y0, hY0h, hY0n, hY0op⟩ := exists_Y hG.neg
  set c := SuperaddPerm.opNorm (-G) with hc
  set Y : Matrix (Fin k) (Fin k) ℂ := ((r : ℝ) : ℂ) • Y0 with hYdef
  have hYh : Y.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hYdef, Matrix.conjTranspose_smul, hY0h.eq]; simp
  have hYre : ∀ M : Matrix (Fin k) (Fin k) ℂ, (M * Y).trace.re = r * (M * Y0).trace.re := by
    intro M
    rw [hYdef, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hYball : Y ∈ tball k r := by
    refine ⟨hYh, (traceNorm_le_iff hYh r).mpr (fun H hH => ?_)⟩
    rw [hYre]
    have := re_trace_le hH.2 hY0h
    nlinarith
  have hsep : ∀ σ ∈ T, ((-G) * σ).trace.re < ((-G) * ρ).trace.re - r * c := by
    intro σ hσ
    have h1 := hfA (σ + Y) ⟨σ, hσ, Y, hYball, rfl⟩
    rw [hGf (σ + Y) ((hTh σ hσ).add hYh)] at h1
    rw [hGf ρ (hSh ρ hρ)] at hfρ
    have e1 : (G * (σ + Y)).trace.re = (G * σ).trace.re + r * (G * Y0).trace.re := by
      rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, hYre]
    have e2 : ∀ M : Matrix (Fin k) (Fin k) ℂ, ((-G) * M).trace.re = -(G * M).trace.re := by
      intro M; rw [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
    rw [e1] at h1
    have h3 : (G * Y0).trace.re ≤ -c := by
      have := hY0op; rw [e2] at this; linarith
    rw [e2, e2]
    nlinarith
  obtain ⟨σ0, hσ0⟩ := hTn
  have hcpos : 0 < c := by
    rcases lt_or_eq_of_le (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (-G))) with h | h
    · exact h
    · exfalso
      have h0 : Matrix.toEuclideanCLM (𝕜 := ℂ) (-G) = 0 := norm_eq_zero.mp h.symm
      have hG0 : -G = 0 := (map_eq_zero_iff _ (Matrix.toEuclideanCLM (𝕜 := ℂ)).injective).mp h0
      have hc0 : c = 0 := by rw [hc, opNorm_def]; exact h.symm
      have := hsep σ0 hσ0
      rw [hG0, hc0] at this
      simp at this
  set H : Matrix (Fin k) (Fin k) ℂ := ((c⁻¹ : ℝ) : ℂ) • (-G) with hHdef
  have hHre : ∀ M : Matrix (Fin k) (Fin k) ℂ, (H * M).trace.re = c⁻¹ * ((-G) * M).trace.re := by
    intro M
    rw [hHdef, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hHball : H ∈ RenyiNonaddAllP.opBall k := by
    constructor
    · unfold Matrix.IsHermitian
      rw [hHdef, Matrix.conjTranspose_smul, hG.neg.eq]; simp
    · rw [opNorm_def, hHdef, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hcpos), ← opNorm_def, ← hc, inv_mul_cancel₀ hcpos.ne']
  have hT : SuperaddPerm.supportFn T H ≤ (H * ρ).trace.re - r := by
    apply supp_le ⟨σ0, hσ0⟩ H
    intro σ hσ
    rw [hHre, hHre]
    have := hsep σ hσ
    have hci : 0 < c⁻¹ := inv_pos.mpr hcpos
    have : c⁻¹ * ((-G) * σ).trace.re < c⁻¹ * (((-G) * ρ).trace.re - r * c) :=
      mul_lt_mul_of_pos_left this hci
    have e : c⁻¹ * (((-G) * ρ).trace.re - r * c) = c⁻¹ * ((-G) * ρ).trace.re - r := by
      field_simp
    linarith
  have hS := supp_ge hSc hρ H
  have := hb H hHball
  linarith

end C3Aux


open RenyiNonaddAllP

theorem solution (k : ℕ) (C K : Set (Matrix (Fin k) (Fin k) ℂ))
    (hCh : ∀ X ∈ C, X.IsHermitian) (hKh : ∀ X ∈ K, X.IsHermitian)
    (hCc : IsCompact C) (hKc : IsCompact K) (hCv : Convex ℝ C) (hKv : Convex ℝ K)
    (hCn : C.Nonempty) (hKn : K.Nonempty) :
    hausdorff1 C K =
      sSup ((fun H => |SuperaddPerm.supportFn C H - SuperaddPerm.supportFn K H|) '' opBall k) := by
  set Φ := fun H => |SuperaddPerm.supportFn C H - SuperaddPerm.supportFn K H| with hΦ
  have hfirst : (fun ρ => sInf ((fun σ => SuperaddPerm.traceNorm (ρ - σ)) '' K)) =
      (fun ρ => C3Aux.dfun K ρ) := rfl
  have himg : (fun σ => sInf ((fun ρ => SuperaddPerm.traceNorm (ρ - σ)) '' C)) '' K =
      (fun σ => C3Aux.dfun C σ) '' K := by
    apply Set.image_congr
    intro σ hσ
    have : (fun ρ => SuperaddPerm.traceNorm (ρ - σ)) '' C =
        (fun ρ => SuperaddPerm.traceNorm (σ - ρ)) '' C := by
      apply Set.image_congr
      intro ρ hρ
      rw [show ρ - σ = -(σ - ρ) by rw [neg_sub], C3Aux.traceNorm_neg' ((hKh σ hσ).sub (hCh ρ hρ))]
    rw [this]; rfl
  have hH : hausdorff1 C K = max (sSup ((fun ρ => C3Aux.dfun K ρ) '' C))
      (sSup ((fun σ => C3Aux.dfun C σ) '' K)) := by
    unfold hausdorff1; rw [hfirst, himg]
  set A := sSup ((fun ρ => C3Aux.dfun K ρ) '' C) with hA
  set B := sSup ((fun σ => C3Aux.dfun C σ) '' K) with hB
  have h0mem : (0 : Matrix (Fin k) (Fin k) ℂ) ∈ opBall k := by
    refine ⟨Matrix.isHermitian_zero, ?_⟩
    rw [C3Aux.opNorm_def, map_zero, norm_zero]; exact zero_le_one
  have hD2C : ∀ H ∈ opBall k, SuperaddPerm.supportFn C H - SuperaddPerm.supportFn K H ≤ A :=
    fun H hH => C3Aux.D2 hCc hKc hCh hKh hCn hKn hH
  have hD2K : ∀ H ∈ opBall k, SuperaddPerm.supportFn K H - SuperaddPerm.supportFn C H ≤ B :=
    fun H hH => C3Aux.D2 hKc hCc hKh hCh hKn hCn hH
  have hΦle : ∀ H ∈ opBall k, Φ H ≤ max A B := by
    intro H hH
    simp only [hΦ]
    rw [abs_le]
    constructor
    · have := hD2K H hH; have := le_max_right A B; linarith
    · have := hD2C H hH; have := le_max_left A B; linarith
  have hbdd : BddAbove (Φ '' opBall k) := ⟨max A B, by rintro _ ⟨H, hH, rfl⟩; exact hΦle H hH⟩
  set Sv := sSup (Φ '' opBall k) with hSv
  have hSle : Sv ≤ max A B := csSup_le ⟨_, ⟨0, h0mem, rfl⟩⟩ (by rintro _ ⟨H, hH, rfl⟩; exact hΦle H hH)
  have hΦSv : ∀ H ∈ opBall k, Φ H ≤ Sv := fun H hH => le_csSup hbdd ⟨H, hH, rfl⟩
  have hS0 : 0 ≤ Sv := le_trans (abs_nonneg _) (hΦSv 0 h0mem)
  have hbC : ∀ H ∈ opBall k, SuperaddPerm.supportFn C H - SuperaddPerm.supportFn K H ≤ Sv :=
    fun H hH => le_trans (le_abs_self _) (hΦSv H hH)
  have hbK : ∀ H ∈ opBall k, SuperaddPerm.supportFn K H - SuperaddPerm.supportFn C H ≤ Sv := by
    intro H hH
    have := hΦSv H hH
    simp only [hΦ] at this
    rw [abs_sub_comm] at this
    exact le_trans (le_abs_self _) this
  have hAle : A ≤ Sv := by
    apply csSup_le (hCn.image _)
    rintro _ ⟨ρ, hρ, rfl⟩
    exact C3Aux.D1 hCc hKc hCh hKh hKv hKn Sv hS0 hbC hρ
  have hBle : B ≤ Sv := by
    apply csSup_le (hKn.image _)
    rintro _ ⟨σ, hσ, rfl⟩
    exact C3Aux.D1 hKc hCc hKh hCh hCv hCn Sv hS0 hbK hσ
  rw [hH]
  exact le_antisymm (max_le hAle hBle) hSle
