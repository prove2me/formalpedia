-- Prove2me | solution 1 for GuanQinQDP.Restricted.Supplement.measure_prepare_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:05:04.483296+00:00
-- url     : https://prove2.me/submissions/3ed7ca27-41b7-4899-8efb-17e13117c935

import Definitions.hex_27.hex_66.Def_GuanQinQDP_Restricted_Model
import Definitions.hex_52.hex_76.Def_GuanQinQDP_Restricted_Supplement_Model

section
open QAlgorithms WildeQIT.EntBreaking

namespace GuanQinQDP.Dev.Reach

open GuanQinQDP.Restricted
open scoped Matrix ComplexOrder

theorem spec {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
  refine ⟨(hH.eigenvectorUnitary : Matrix n n ℂ), ?_, ?_, ?_⟩
  · exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  · exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [Matrix.star_eq_conjTranspose] at this
    exact this

theorem factor {n : Type} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ) (h : σ.PosSemidef) :
    ∃ B : Matrix n n ℂ, σ = Bᴴ * B := by
  obtain ⟨U, hU1, hU2, hs⟩ := spec σ h.isHermitian
  set D : Matrix n n ℂ := Matrix.diagonal (fun i => ((Real.sqrt (h.isHermitian.eigenvalues i) : ℝ) : ℂ)) with hDdef
  have hD : Dᴴ * D = Matrix.diagonal (fun i => ((h.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
    rw [hDdef, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i : 1
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (h.eigenvalues_nonneg i)]
  refine ⟨D * Uᴴ, ?_⟩
  calc σ = U * (Dᴴ * D) * Uᴴ := by rw [hD, ← hs]
    _ = (D * Uᴴ)ᴴ * (D * Uᴴ) := by simp [Matrix.mul_assoc]

noncomputable def kraus {I κ : Type} [Fintype I] [Fintype κ] (K : κ → Matrix I I ℂ) :
    Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
  ∑ k, (LinearMap.mulLeft ℂ (K k)) ∘ₗ (LinearMap.mulRight ℂ (K k)ᴴ)

theorem kraus_apply {I κ : Type} [Fintype I] [Fintype κ] (K : κ → Matrix I I ℂ)
    (X : Matrix I I ℂ) : kraus K X = ∑ k, K k * X * (K k)ᴴ := by
  simp [kraus, LinearMap.sum_apply, Matrix.mul_assoc]

theorem kraus_idTensor {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] (K : κ → Matrix I I ℂ)
    (r : ℕ) (X : Matrix (Fin r × I) (Fin r × I) ℂ) :
    idTensorSuperop (⇑(kraus K)) X =
      ∑ k, Matrix.kronecker (1 : Matrix (Fin r) (Fin r) ℂ) (K k) * X *
        (Matrix.kronecker (1 : Matrix (Fin r) (Fin r) ℂ) (K k))ᴴ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [idTensorSuperop, Matrix.of_apply, kraus_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.sum_ite_eq, ite_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [apply_ite (starRingEnd ℂ), map_zero, mul_ite, mul_zero]
  conv_rhs => rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

theorem kraus_cp {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] (K : κ → Matrix I I ℂ) :
    QAlgorithms.Entanglement.IsCompletelyPositive (kraus K) := by
  intro r X hX
  rw [kraus_idTensor]
  exact Matrix.posSemidef_sum _ fun k _ => hX.mul_mul_conjTranspose_same _

end GuanQinQDP.Dev.Reach

namespace GuanQinQDP.Restricted

open GuanQinQDP.Dev.Reach
open scoped Matrix ComplexOrder

end GuanQinQDP.Restricted
end

section
open QAlgorithms
open scoped Matrix ComplexOrder

namespace GuanQinQDP.Dev.PureMember

theorem spec {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
  refine ⟨(hH.eigenvectorUnitary : Matrix n n ℂ), ?_, ?_, ?_⟩
  · exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  · exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [Matrix.star_eq_conjTranspose] at this
    exact this


theorem sub_sum {n : Type} [Fintype n] (d : n → ℝ) (f : n → ℂ) (hf : ∀ k, d k = 0 → f k = 0) :
    ∑ k : {k : n // d k ≠ 0}, f k.1 = ∑ k, f k := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun k => d k ≠ 0) (by simp) f]
  rw [Finset.sum_filter_of_ne]
  intro k _ hk
  intro h
  exact hk (hf k (by simpa using h))

/-- A rank factorization of a PSD matrix. -/
theorem fact {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) :
    ∃ (l : Type) (_ : Fintype l) (_ : DecidableEq l) (W : Matrix n l ℂ),
      ρ = W * Wᴴ ∧ (∀ K : Matrix l l ℂ, W * K * Wᴴ = 0 → K = 0) ∧
      (Fintype.card l = 1 → ∃ ψ : EuclideanSpace ℂ n, ρ = pureDensity ψ) ∧
      (Fintype.card l = 0 → ρ = 0) := by
  classical
  obtain ⟨U, hU1, hU2, hs⟩ := spec ρ hρ.isHermitian
  set d : n → ℝ := fun i => hρ.isHermitian.eigenvalues i with hd
  have hd0 : ∀ i, 0 ≤ d i := fun i => hρ.eigenvalues_nonneg i
  let l := {k : n // d k ≠ 0}
  let W : Matrix n l ℂ := Matrix.of fun a k => U a k.1 * ((Real.sqrt (d k.1) : ℝ) : ℂ)
  have hsq : ∀ k, ((Real.sqrt (d k) : ℝ) : ℂ) * ((Real.sqrt (d k) : ℝ) : ℂ) = (d k : ℂ) := by
    intro k
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd0 k)]
  have hW : ρ = W * Wᴴ := by
    ext a b
    have h1 : ρ a b = ∑ k, U a k * (d k : ℂ) * star (U b k) := by
      conv_lhs => rw [hs]
      simp [Matrix.mul_apply, Matrix.diagonal, Matrix.conjTranspose_apply, hd,
        Finset.sum_ite_eq, mul_comm, mul_left_comm]
    rw [h1]
    simp only [Matrix.mul_apply, W, Matrix.of_apply, Matrix.conjTranspose_apply]
    have h2 : ∀ k : l, U a k.1 * ((Real.sqrt (d k.1) : ℝ) : ℂ) * star (U b k.1 * ((Real.sqrt (d k.1) : ℝ) : ℂ))
        = U a k.1 * (d k.1 : ℂ) * star (U b k.1) := by
      intro k
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [← hsq k.1]; ring
    simp only [h2]
    exact (sub_sum d (fun k => U a k * (d k : ℂ) * star (U b k)) (fun k hk => by simp [hk])).symm
  have hWW : Wᴴ * W = Matrix.diagonal (fun k : l => (d k.1 : ℂ)) := by
    ext j k
    have h1 := congr_fun (congr_fun hU1 j.1) k.1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1 ⊢
    simp only [W, Matrix.of_apply, Matrix.diagonal_apply]
    have h3 : ∀ x, star (U x j.1 * ((Real.sqrt (d j.1) : ℝ) : ℂ)) * (U x k.1 * ((Real.sqrt (d k.1) : ℝ) : ℂ))
        = (((Real.sqrt (d j.1) : ℝ) : ℂ) * ((Real.sqrt (d k.1) : ℝ) : ℂ)) * (star (U x j.1) * U x k.1) := by
      intro x
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    simp only [h3, ← Finset.mul_sum, h1]
    by_cases h : j = k
    · subst h; simp [hsq]
    · have : j.1 ≠ k.1 := fun e => h (Subtype.ext e)
      simp [h, this]
  refine ⟨l, inferInstance, inferInstance, W, hW, ?_, ?_, ?_⟩
  · intro K hK
    have h0 : (Wᴴ * W) * K * (Wᴴ * W) = 0 := by
      calc (Wᴴ * W) * K * (Wᴴ * W) = Wᴴ * (W * K * Wᴴ) * W := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hK]; simp
    rw [hWW] at h0
    ext i j
    have := congr_fun (congr_fun h0 i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    simp only [Matrix.zero_apply] at this
    have hi : (d i.1 : ℂ) ≠ 0 := by exact_mod_cast i.2
    have hj : (d j.1 : ℂ) ≠ 0 := by exact_mod_cast j.2
    simpa [hi, hj] using this
  · intro hc
    obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp hc
    refine ⟨WithLp.toLp 2 (fun a => W a x), ?_⟩
    ext a b
    rw [hW]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureDensity, Matrix.of_apply]
    rw [Fintype.sum_eq_single x (fun y hy => absurd (hx y) hy)]
    rfl
  · intro hc
    haveI : IsEmpty l := Fintype.card_eq_zero_iff.mp hc
    rw [hW]
    ext a b
    simp [Matrix.mul_apply]


open GuanQinQDP.Restricted


theorem entry_le {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (hρ : IsDensityMatrix ρ)
    (a b : n) : ‖ρ a b‖ ≤ 1 := by
  obtain ⟨l, _, _, W, hW, -⟩ := fact ρ hρ.1
  have hr : ∀ a, (ρ a a).re = ∑ k, ‖W a k‖ ^ 2 := by
    intro a
    rw [hW]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  have hr0 : ∀ a, 0 ≤ ∑ k, ‖W a k‖ ^ 2 := fun a => Finset.sum_nonneg fun k _ => by positivity
  have hrle : ∀ a, ∑ k, ‖W a k‖ ^ 2 ≤ 1 := by
    intro a
    have h1 : (1 : ℝ) = ∑ a, (ρ a a).re := by
      have := congrArg Complex.re hρ.2
      simpa [Matrix.trace, Complex.re_sum] using this.symm
    rw [h1]
    calc ∑ k, ‖W a k‖ ^ 2 = (ρ a a).re := (hr a).symm
      _ ≤ ∑ a, (ρ a a).re := Finset.single_le_sum (f := fun a => (ρ a a).re)
          (fun j _ => by rw [hr]; exact hr0 j) (Finset.mem_univ a)
  have : ρ a b = ∑ k, W a k * star (W b k) := by
    rw [hW]; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [this]
  calc ‖∑ k, W a k * star (W b k)‖ ≤ ∑ k, ‖W a k * star (W b k)‖ := norm_sum_le _ _
    _ ≤ ∑ k, ((‖W a k‖ ^ 2 + ‖W b k‖ ^ 2) / 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, norm_star]
        nlinarith [sq_nonneg (‖W a k‖ - ‖W b k‖)]
    _ = ((∑ k, ‖W a k‖ ^ 2) + ∑ k, ‖W b k‖ ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ 1 := by linarith [hrle a, hrle b]

theorem isClosed_psd {n : Type} [Fintype n] [DecidableEq n] :
    IsClosed {ρ : Matrix n n ℂ | ρ.PosSemidef} := by
  have : {ρ : Matrix n n ℂ | ρ.PosSemidef} =
      {ρ : Matrix n n ℂ | ρᴴ = ρ} ∩ ⋂ x : n → ℂ, {ρ : Matrix n n ℂ | 0 ≤ star x ⬝ᵥ (ρ *ᵥ x)} := by
    ext ρ
    simp [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
  rw [this]
  refine IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop)


section Main

variable {R : Type} [Fintype R] [DecidableEq R]

end Main

end GuanQinQDP.Dev.PureMember
namespace GuanQinQDP.Restricted

open GuanQinQDP.Dev.PureMember

end GuanQinQDP.Restricted
end

section
open QAlgorithms QAlgorithms.Entanglement GuanQinQDP.Restricted
open scoped Matrix ComplexOrder

namespace GuanQinQDP.Dev.MeasPrep

open GuanQinQDP.Restricted.Supplement
open GuanQinQDP.Dev.Reach (kraus kraus_apply kraus_cp)

abbrev QM : Type := Matrix Qubit Qubit ℂ
abbrev QMap : Type := QM →ₗ[ℂ] QM

/-! ### Part 2: Choi functionals -/

/-- matrix unit -/
def E (a b : Qubit) : QM := Matrix.of fun i j => if a = i ∧ b = j then 1 else 0

/-- The unnormalised maximally entangled projector `|Ω⟩⟨Ω|`. -/
def Om : Matrix (Fin 2 × Qubit) (Fin 2 × Qubit) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0

theorem choi_entry (M : QMap) (a b : Fin 2) (i j : Qubit) :
    idTensorSuperop (⇑M) Om (a, i) (b, j) = M (E a b) i j := by
  simp only [idTensorSuperop, Matrix.of_apply, Om, E]

/-- trace of the Choi matrix -/
noncomputable def trF (M : QMap) : ℝ := (∑ a : Qubit, ∑ i : Qubit, M (E a a) i i).re

/-- `⟨Ω|J|Ω⟩` -/
noncomputable def qF (M : QMap) : ℝ := (∑ a : Qubit, ∑ b : Qubit, M (E a b) a b).re

theorem trF_sub (M N : QMap) : trF (M - N) = trF M - trF N := by
  simp [trF, Finset.sum_sub_distrib]

theorem qF_sub (M N : QMap) : qF (M - N) = qF M - qF N := by
  simp [qF, Finset.sum_sub_distrib]

theorem trF_smul (c : ℝ) (M : QMap) : trF ((c : ℂ) • M) = c * trF M := by
  simp [trF, ← Finset.mul_sum, Complex.re_ofReal_mul]

theorem qF_smul (c : ℝ) (M : QMap) : qF ((c : ℂ) • M) = c * qF M := by
  simp [qF, ← Finset.mul_sum, Complex.re_ofReal_mul]

/-- the vector `Ω` -/
def omv : Fin 2 × Qubit → ℂ := fun p => if p.1 = p.2 then 1 else 0

theorem Om_psd : Om.PosSemidef := by
  have := Matrix.posSemidef_vecMulVec_self_star omv
  convert this using 1
  ext p q
  simp [Om, omv, Matrix.vecMulVec_apply]
  by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2 <;> simp [h1, h2]

theorem cp_tests (M : QMap) (hM : IsCompletelyPositive M) :
    0 ≤ trF M ∧ 0 ≤ qF M ∧ 0 ≤ trF M - qF M / 2 := by
  have hY := hM 2 Om Om_psd
  have hd : ∀ a i, 0 ≤ M (E a a) i i := fun a i => by
    have := hY.diag_nonneg (i := (a, i)); rwa [choi_entry] at this
  have t1 := hY.dotProduct_mulVec_nonneg omv
  have t2 := hY.dotProduct_mulVec_nonneg
    (fun p => if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0)
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, choi_entry, omv] at t1 t2
  have h1 := (Complex.nonneg_iff.mp t1).1
  have h2 := (Complex.nonneg_iff.mp t2).1
  have d1 := (Complex.nonneg_iff.mp (hd 0 0)).1
  have d2 := (Complex.nonneg_iff.mp (hd 0 1)).1
  have d3 := (Complex.nonneg_iff.mp (hd 1 0)).1
  have d4 := (Complex.nonneg_iff.mp (hd 1 1)).1
  simp [trF, qF, Fin.sum_univ_two, omv] at h1 h2 ⊢
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ### The depolarizing map with spectral ratio `r` -/

noncomputable def kr2 (α β : ℝ) : Fin 4 → QM := fun k =>
  match k with
  | 0 => (α : ℂ) • (1 : QM)
  | 1 => (β : ℂ) • !![0, 1; 1, 0]
  | 2 => (β : ℂ) • !![0, -Complex.I; Complex.I, 0]
  | 3 => (β : ℂ) • !![1, 0; 0, -1]

theorem kr2_apply (α β : ℝ) (N : QM) :
    kraus (kr2 α β) N = (((α ^ 2 - β ^ 2 : ℝ)) : ℂ) • N + (((2 * β ^ 2 : ℝ)) : ℂ) • (N.trace • (1 : QM)) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, N = !![a, b; c, d] := ⟨_, _, _, _, Matrix.eta_fin_two N⟩
  rw [kraus_apply, Fin.sum_univ_four]
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp only [kr2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.add_apply, Matrix.trace_fin_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne, smul_eq_mul, Complex.star_def, map_neg, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Matrix.trace, Matrix.diag_apply, Fin.isValue, Matrix.vecHead, Matrix.vecTail,
    Function.comp, Fin.succ_zero_eq_one, ne_eq, Fin.zero_eta, Fin.mk_one, Nat.reduceAdd, one_ne_zero,
    not_false_eq_true, Matrix.one_apply_ne, mul_zero, zero_mul, mul_one, mul_neg, neg_mul, neg_neg,
    zero_add, add_zero, Matrix.one_apply, if_true, if_false, Fin.sum_univ_two]
  all_goals (simp; push_cast; ring_nf; try simp [Complex.I_sq]; try ring)

noncomputable def depol (r : ℝ) : QMap :=
  kraus (kr2 (Real.sqrt ((2 * r - 1) / (2 * (r + 1)))) (Real.sqrt (1 / (2 * (r + 1)))))

theorem depol_cp (r : ℝ) : IsCompletelyPositive (depol r) := kraus_cp _

theorem depol_apply (r : ℝ) (hr : 1 ≤ r) (N : QM) :
    depol r N = (((r - 1) / (r + 1) : ℝ) : ℂ) • N + ((1 / (r + 1) : ℝ) : ℂ) • (N.trace • (1 : QM)) := by
  have h1 : 0 < r + 1 := by linarith
  rw [depol, kr2_apply, Real.sq_sqrt (div_nonneg (by linarith) (by linarith)),
    Real.sq_sqrt (by positivity)]
  congr 3 <;> field_simp <;> ring

theorem depol_unital (r : ℝ) (hr : 1 ≤ r) : depol r 1 = 1 := by
  have h1 : 0 < r + 1 := by linarith
  rw [depol_apply r hr]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two] <;> push_cast <;> field_simp <;> try ring

theorem depol_ratio (r : ℝ) (hr : 1 ≤ r) : SpectralRatioLe (depol r) r := by
  intro N hN h
  have h1 : 0 < r + 1 := by linarith
  set s : ℝ := (r - 1) / (r + 1) with hs
  set c : ℝ := 1 / (r + 1) with hc
  have hs0 : 0 ≤ s := div_nonneg (by linarith) h1.le
  have hc0 : 0 < c := by positivity
  have hsc : s + 2 * c = 1 := by rw [hs, hc]; field_simp; ring
  have hrc : 1 - c = r * c := by rw [hc]; field_simp; ring
  set t : ℝ := N.trace.re with ht
  have ht0 : 0 ≤ t := by
    have := hN.trace_nonneg
    exact (Complex.nonneg_iff.mp this).1
  have hlow : ∀ k, c * t ≤ h.eigenvalues k := by
    intro k
    rw [h.eigenvalues_eq k]
    set v := h.eigenvectorBasis k with hv
    have hn : star (⇑v) ⬝ᵥ ⇑v = 1 := by
      have := h.eigenvectorBasis.orthonormal.1 k
      have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
      rw [dotProduct_comm]; rw [this] at h2; simpa using h2
    have hN' : 0 ≤ star (⇑v) ⬝ᵥ (N *ᵥ ⇑v) := hN.dotProduct_mulVec_nonneg _
    have e : star (⇑v) ⬝ᵥ (depol r N *ᵥ ⇑v) =
        (s : ℂ) * (star (⇑v) ⬝ᵥ (N *ᵥ ⇑v)) + (c : ℂ) * N.trace := by
      rw [depol_apply r hr, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, dotProduct_smul, hn]
      simp only [smul_eq_mul, mul_one]
      rfl
    rw [e]
    have := (Complex.nonneg_iff.mp hN').1
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.re_ofReal_mul]
    nlinarith
  have hsum : h.eigenvalues 0 + h.eigenvalues 1 = t := by
    have e : (depol r N).trace = ∑ i, ((h.eigenvalues i : ℝ) : ℂ) := h.trace_eq_sum_eigenvalues
    have tr1 : (depol r N).trace = N.trace := by
      rw [depol_apply r hr]
      simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
      have hscc : (s : ℂ) + 2 * c = 1 := by exact_mod_cast hsc
      have : ((Fintype.card Qubit : ℕ) : ℂ) = 2 := by simp [Qubit]
      rw [this]
      linear_combination N.trace * hscc
    rw [tr1] at e
    have e2 := congrArg Complex.re e
    simp only [Fin.sum_univ_two, Complex.add_re, Complex.ofReal_re] at e2
    rw [← e2]
  have hup : ∀ k, h.eigenvalues k ≤ r * (c * t) := by
    intro k
    fin_cases k
    · have := hlow 1; simp only [Fin.zero_eta]; nlinarith
    · have := hlow 0; simp only [Fin.mk_one]; nlinarith
  have hinf : c * t ≤ ⨅ k, h.eigenvalues k := le_ciInf hlow
  refine ciSup_le fun k => ?_
  calc h.eigenvalues k ≤ r * (c * t) := hup k
    _ ≤ r * ⨅ k, h.eigenvalues k := by gcongr

theorem trace_mul_nonneg' (A B : QM) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  obtain ⟨C, rfl⟩ := GuanQinQDP.Dev.Reach.factor B hB
  have : (A * (Cᴴ * C)).trace = (C * A * Cᴴ).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [this]
  exact (hA.mul_mul_conjTranspose_same C).trace_nonneg

theorem one_sub_psd (τ : QM) (hτ : τ.PosSemidef) (ht : τ.trace = 1) : (1 - τ).PosSemidef := by
  have hJ : (1 - τ) = (!![0, 1; -1, 0] : QM) * τ.transpose * (!![0, 1; -1, 0] : QM)ᴴ := by
    have h1 : τ 0 0 + τ 1 1 = 1 := by simpa [Matrix.trace_fin_two] using ht
    obtain ⟨a, b, c, d, hτe⟩ : ∃ a b c d, τ = !![a, b; c, d] := ⟨_, _, _, _, Matrix.eta_fin_two τ⟩
    rw [hτe] at h1 ⊢
    simp at h1
    obtain rfl : d = 1 - a := by linear_combination h1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.vecMul, dotProduct, Matrix.vecHead, Matrix.vecTail]
  rw [hJ]
  exact hτ.transpose.mul_mul_conjTranspose_same _

theorem tr_le (τ F : QM) (hτ : τ.PosSemidef) (ht : τ.trace = 1) (hF : F.PosSemidef) :
    (τ * F).trace.re ≤ F.trace.re := by
  have h1 := trace_mul_nonneg' _ _ (one_sub_psd τ hτ ht) hF
  rw [sub_mul, Matrix.trace_sub, Matrix.one_mul] at h1
  have := (Complex.nonneg_iff.mp h1).1
  simp only [Complex.sub_re] at this
  linarith

theorem tr_E (τ : QM) (a b : Qubit) : (τ * E a b).trace = τ b a := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, E, Matrix.of_apply]
  simp [Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp

theorem mp_tests (T : QMap) (hT : IsMeasurePrepare T) : qF T ≤ trF T := by
  obtain ⟨m, τ, F, hτ, hF, hT⟩ := hT
  have eT : ∀ a b, T (E a b) = ∑ x, (τ x b a) • F x := by
    intro a b; rw [hT]; simp only [tr_E]
  have hq : qF T = ∑ x, ((τ x * F x).trace).re := by
    simp only [qF, eT, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Fin.sum_univ_two, ← Finset.sum_add_distrib, Complex.re_sum]
    exact Finset.sum_congr rfl fun x _ => by congr 1; ring
  have hr : trF T = ∑ x, ((F x).trace).re := by
    simp only [trF, eT, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two, ← Finset.sum_add_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have ht := (hτ x).2
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at ht
    have : (τ x 0 0 * F x 0 0 + τ x 0 0 * F x 1 1 + (τ x 1 1 * F x 0 0 + τ x 1 1 * F x 1 1)) =
        (τ x 0 0 + τ x 1 1) * (F x 0 0 + F x 1 1) := by ring
    rw [this, ht, one_mul]
  rw [hq, hr]
  exact Finset.sum_le_sum fun x _ => tr_le _ _ (hτ x).1 (hτ x).2 (hF x)

theorem depol_trF (r : ℝ) (hr : 1 ≤ r) : trF (depol r) = 2 := by
  have h1 : 0 < r + 1 := by linarith
  have : (∑ a : Qubit, ∑ i : Qubit, depol r (E a a) i i) = ((2 : ℝ) : ℂ) := by
    simp only [Fin.sum_univ_two, depol_apply r hr, E]
    simp [Matrix.trace_fin_two]
    push_cast
    have : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast h1.ne'
    field_simp
    ring
  rw [trF, this, Complex.ofReal_re]

theorem depol_qF (r : ℝ) (hr : 1 ≤ r) : qF (depol r) = (4 * r - 2) / (r + 1) := by
  have h1 : 0 < r + 1 := by linarith
  have : (∑ a : Qubit, ∑ b : Qubit, depol r (E a b) a b) = (((4 * r - 2) / (r + 1) : ℝ) : ℂ) := by
    simp only [Fin.sum_univ_two, depol_apply r hr, E]
    simp [Matrix.trace_fin_two]
    push_cast
    have : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast h1.ne'
    field_simp
    ring
  rw [qF, this, Complex.ofReal_re]

theorem part2 : ∀ r : ℝ, 1 ≤ r → ∀ t : ℝ, t < gcost r →
      ∃ Λ : Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ,
        IsCompletelyPositive Λ ∧ Λ 1 = 1 ∧ SpectralRatioLe Λ r ∧
          ¬ ∃ T : Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ,
            IsMeasurePrepare T ∧ CPLe Λ T ∧ CPLe T ((t : ℂ) • Λ) := by
  intro r hr t ht
  have h1 : 0 < r + 1 := by linarith
  refine ⟨depol r, depol_cp r, depol_unital r hr, depol_ratio r hr, ?_⟩
  rintro ⟨T, hT, hc1, hc2⟩
  have a := cp_tests _ hc1
  have b := cp_tests _ hc2
  have hm := mp_tests T hT
  simp only [trF_sub, qF_sub, trF_smul, qF_smul, depol_trF r hr, depol_qF r hr] at a b
  set Q := (4 * r - 2) / (r + 1) with hQ
  have hQ2 : 2 - Q / 2 = 3 / (r + 1) := by rw [hQ]; field_simp; ring
  have hQ3 : Q / 2 = (2 * r - 1) / (r + 1) := by rw [hQ]; field_simp; ring
  have t1 : 1 ≤ t := by nlinarith [a.1, b.1]
  have t2 : (2 * r - 1) / 3 ≤ t := by
    have key : Q / 2 ≤ t * (2 - Q / 2) := by nlinarith [a.1, a.2.1, b.2.2, hm]
    rw [hQ2, hQ3] at key
    rw [← mul_div_assoc, le_div_iff₀ h1] at key
    have e : (2 * r - 1) / (r + 1) * (r + 1) = 2 * r - 1 := by field_simp
    linarith
  have : gcost r ≤ t := max_le t1 t2
  linarith

/-! ### Part 1: glue -/

theorem cp_add {M N : QMap} (hM : IsCompletelyPositive M) (hN : IsCompletelyPositive N) :
    IsCompletelyPositive (M + N) := by
  intro r X hX
  have : idTensorSuperop (⇑(M + N)) X = idTensorSuperop (⇑M) X + idTensorSuperop (⇑N) X := by
    ext p q; simp [idTensorSuperop]
  rw [this]
  exact (hM r X hX).add (hN r X hX)

theorem cp_smul {M : QMap} (c : ℝ) (hc : 0 ≤ c) (hM : IsCompletelyPositive M) :
    IsCompletelyPositive ((c : ℂ) • M) := by
  intro r X hX
  have : idTensorSuperop (⇑((c : ℂ) • M)) X = (c : ℂ) • idTensorSuperop (⇑M) X := by
    ext p q; simp [idTensorSuperop]
  rw [this]
  exact (hM r X hX).smul (by exact_mod_cast hc)

/-- the replacement map `N ↦ Tr N · 1` -/
noncomputable def repl : QMap := (Matrix.traceLinearMap Qubit ℂ ℂ).smulRight (1 : QM)

theorem repl_apply (N : QM) : repl N = N.trace • (1 : QM) := rfl

theorem repl_cp : IsCompletelyPositive repl := by
  have : repl = kraus (kr2 (1 / Real.sqrt 2) (1 / Real.sqrt 2)) := by
    ext N : 1
    rw [kr2_apply, repl_apply]
    have h2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h2]
    simp only [sub_self, Complex.ofReal_zero, zero_smul, zero_add]
    norm_num
  rw [this]; exact kraus_cp _

/-- the regularisation `(1-ν)Λ + (ν/2) Tr(·) 1` -/
noncomputable def mix (ν : ℝ) (Λ : QMap) : QMap :=
  ((1 - ν : ℝ) : ℂ) • Λ + ((ν / 2 : ℝ) : ℂ) • repl

theorem mix_cp (ν : ℝ) (h0 : 0 ≤ ν) (h1 : ν ≤ 1) {Λ : QMap} (hΛ : IsCompletelyPositive Λ) :
    IsCompletelyPositive (mix ν Λ) :=
  cp_add (cp_smul _ (by linarith) hΛ) (cp_smul _ (by linarith) repl_cp)

theorem mix_unital (ν : ℝ) {Λ : QMap} (hΛ : Λ 1 = 1) : mix ν Λ 1 = 1 := by
  simp only [mix, LinearMap.add_apply, LinearMap.smul_apply, hΛ, repl_apply, Matrix.trace_one]
  have : ((Fintype.card Qubit : ℕ) : ℂ) = 2 := by simp [Qubit]
  rw [this, smul_smul, ← add_smul]
  push_cast
  ring_nf
  simp

/-- strictly positive Choi operator -/
def FullRank (Λ : QMap) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ IsCompletelyPositive (Λ - (ε : ℂ) • repl)

theorem mix_fullRank (ν : ℝ) (h0 : 0 < ν) (h1 : ν < 1) {Λ : QMap} (hΛ : IsCompletelyPositive Λ) :
    FullRank (mix ν Λ) := by
  refine ⟨ν / 2, by positivity, ?_⟩
  have : mix ν Λ - ((ν / 2 : ℝ) : ℂ) • repl = ((1 - ν : ℝ) : ℂ) • Λ := by
    simp [mix]
  rw [this]
  exact cp_smul _ (by linarith) hΛ

theorem rayleigh_bounds {H : QM} (h : H.IsHermitian) (v : Qubit → ℂ) (hv : star v ⬝ᵥ v = 1) :
    (⨅ k, h.eigenvalues k) ≤ (star v ⬝ᵥ (H *ᵥ v)).re ∧
      (star v ⬝ᵥ (H *ᵥ v)).re ≤ ⨆ k, h.eigenvalues k := by
  obtain ⟨U, hU1, hU2, hs⟩ := GuanQinQDP.Dev.Reach.spec H h
  set D : QM := Matrix.diagonal (fun i => ((h.eigenvalues i : ℝ) : ℂ)) with hD
  set w : Qubit → ℂ := Uᴴ *ᵥ v with hw
  have e1 : star v ⬝ᵥ (H *ᵥ v) = star w ⬝ᵥ (D *ᵥ w) := by
    rw [hs, hw, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have e2 : star w ⬝ᵥ w = 1 := by
    rw [hw, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec, hv]
  have e3 : (star v ⬝ᵥ (H *ᵥ v)).re = ∑ k, h.eigenvalues k * Complex.normSq (w k) := by
    rw [e1]
    simp [dotProduct, hD, Matrix.mulVec_diagonal, Complex.re_sum]
    simp only [Complex.normSq_apply, Fin.sum_univ_two]
    ring
  have e4 : ∑ k, Complex.normSq (w k) = 1 := by
    have := congrArg Complex.re e2
    simp [dotProduct, Complex.re_sum] at this
    simpa [Complex.normSq_apply, mul_comm] using this
  have hn : ∀ k, 0 ≤ Complex.normSq (w k) := fun k => Complex.normSq_nonneg _
  have hbdd1 : BddAbove (Set.range h.eigenvalues) := Set.finite_range _ |>.bddAbove
  have hbdd2 : BddBelow (Set.range h.eigenvalues) := Set.finite_range _ |>.bddBelow
  rw [e3]
  constructor
  · calc (⨅ k, h.eigenvalues k) = ∑ k, (⨅ k, h.eigenvalues k) * Complex.normSq (w k) := by
          rw [← Finset.mul_sum, e4, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (ciInf_le hbdd2 k) (hn k)
  · calc _ ≤ ∑ k, (⨆ k, h.eigenvalues k) * Complex.normSq (w k) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (le_ciSup hbdd1 k) (hn k)
      _ = _ := by rw [← Finset.mul_sum, e4, mul_one]

theorem eigvec_unit {H : QM} (h : H.IsHermitian) (k : Qubit) :
    star (⇑(h.eigenvectorBasis k)) ⬝ᵥ ⇑(h.eigenvectorBasis k) = 1 := by
  set v := h.eigenvectorBasis k with hv
  have := h.eigenvectorBasis.orthonormal.1 k
  have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
  rw [dotProduct_comm]; rw [this] at h2; simpa using h2

theorem cp_pos' (Φ : QMap) (hΦ : IsCompletelyPositive Φ) (X : QM) (hX : X.PosSemidef) :
    (Φ X).PosSemidef := by
  have h1 := hΦ 1 (X.submatrix (fun p : Fin 1 × Qubit => p.2) (fun p : Fin 1 × Qubit => p.2))
    (hX.submatrix _)
  have h2 := h1.submatrix (fun j : Qubit => ((0 : Fin 1), j))
  convert h2 using 1
  ext p q
  rfl

theorem mix_ratio (ν : ℝ) (h0 : 0 ≤ ν) (h1 : ν ≤ 1) {Λ : QMap} (hΛ : IsCompletelyPositive Λ)
    (r : ℝ) (hr : 1 ≤ r) (hratio : SpectralRatioLe Λ r) : SpectralRatioLe (mix ν Λ) r := by
  intro N hN hh
  have hP := cp_pos' Λ hΛ N hN
  have hH := hP.isHermitian
  have hrat := hratio N hN hH
  set Mx := ⨆ k, hH.eigenvalues k with hMx
  set Mn := ⨅ k, hH.eigenvalues k with hMn
  have hT : N.trace = ((N.trace.re : ℝ) : ℂ) := by
    have := (Complex.nonneg_iff.mp hN.trace_nonneg).2
    exact Complex.ext (by simp) (by simpa using this.symm)
  set t := N.trace.re with ht
  have ht0 : 0 ≤ t := (Complex.nonneg_iff.mp hN.trace_nonneg).1
  have key : ∀ k, hh.eigenvalues k = (1 - ν) * (star (⇑(hh.eigenvectorBasis k)) ⬝ᵥ
      (Λ N *ᵥ ⇑(hh.eigenvectorBasis k))).re + ν / 2 * t := by
    intro k
    rw [hh.eigenvalues_eq k]
    have hu := eigvec_unit hh k
    set v := ⇑(hh.eigenvectorBasis k)
    have e : star v ⬝ᵥ (mix ν Λ N *ᵥ v) = ((1 - ν : ℝ) : ℂ) * (star v ⬝ᵥ (Λ N *ᵥ v)) +
        ((ν / 2 : ℝ) : ℂ) * N.trace := by
      simp only [mix, LinearMap.add_apply, LinearMap.smul_apply, repl_apply]
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, dotProduct_smul, hu]
      simp only [smul_eq_mul, mul_one]
    rw [RCLike.re_to_complex, e, hT]
    simp [Complex.add_re, Complex.re_ofReal_mul]
  have hc : 0 ≤ ν / 2 * t := by positivity
  refine ciSup_le fun k => ?_
  have up := (rayleigh_bounds hH _ (eigvec_unit hh k)).2
  have lows : (1 - ν) * Mn + ν / 2 * t ≤ ⨅ k, hh.eigenvalues k := by
    refine le_ciInf fun l => ?_
    rw [key l]
    have := (rayleigh_bounds hH _ (eigvec_unit hh l)).1
    nlinarith
  rw [key k]
  have h3 : (1 - ν) * Mx ≤ r * ((1 - ν) * Mn) := by nlinarith
  have h4 : ν / 2 * t ≤ r * (ν / 2 * t) := by nlinarith
  calc (1 - ν) * _ + ν / 2 * t ≤ (1 - ν) * Mx + ν / 2 * t := by nlinarith
    _ ≤ r * ((1 - ν) * Mn + ν / 2 * t) := by nlinarith
    _ ≤ r * ⨅ k, hh.eigenvalues k := by gcongr

/-- a measure-and-prepare sandwich of factor `g` -/
def SepSandwich (Λ : QMap) (g : ℝ) : Prop :=
  ∃ T : QMap, IsMeasurePrepare T ∧ CPLe Λ T ∧ CPLe T ((g : ℂ) • Λ)

/-! ### Step 5: compactness -/

abbrev V : Type := Qubit → Qubit → Qubit → Qubit → ℂ

noncomputable def co (T : QMap) : V := fun a b i j => T (E a b) i j

theorem sum_E (N : QM) : N = ∑ a, ∑ b, N a b • E a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.sum_apply, E, Fin.sum_univ_two]

theorem apply_eq (T : QMap) (N : QM) (i j : Qubit) :
    T N i j = ∑ a, ∑ b, N a b * T (E a b) i j := by
  conv_lhs => rw [sum_E N]
  simp [map_sum, Matrix.sum_apply]

noncomputable def ofco (v : V) : QMap where
  toFun N := Matrix.of fun i j => ∑ a, ∑ b, N a b * v a b i j
  map_add' N M := by ext i j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c N := by ext i j; simp [Fin.sum_univ_two]; ring

theorem ofco_apply (v : V) (N : QM) (i j : Qubit) :
    ofco v N i j = ∑ a, ∑ b, N a b * v a b i j := rfl

theorem ofco_E (v : V) (a b : Qubit) (i j : Qubit) : ofco v (E a b) i j = v a b i j := by
  rw [ofco_apply]
  fin_cases a <;> fin_cases b <;> simp [E, Fin.sum_univ_two]

theorem ofco_co (T : QMap) : ofco (co T) = T := by
  ext N : 1
  ext i j
  rw [ofco_apply, apply_eq T N i j]
  rfl

theorem closed_cp {P : Type*} [TopologicalSpace P] (M : P → QMap)
    (hM : ∀ a b i j, Continuous fun p => M p (E a b) i j) :
    IsClosed {p | IsCompletelyPositive (M p)} := by
  have : {p | IsCompletelyPositive (M p)} = ⋂ r : ℕ, ⋂ X : Matrix (Fin r × Qubit) (Fin r × Qubit) ℂ,
      ⋂ (_ : X.PosSemidef), {p | (idTensorSuperop (⇑(M p)) X).PosSemidef} := by
    ext p; simp [IsCompletelyPositive]
  rw [this]
  refine isClosed_iInter fun r => isClosed_iInter fun X => isClosed_iInter fun _ => ?_
  refine GuanQinQDP.Dev.PureMember.isClosed_psd.preimage ?_
  refine continuous_matrix fun p q => ?_
  have e : ∀ p', idTensorSuperop (⇑(M p')) X p q =
      ∑ a, ∑ b, X (p.1, a) (q.1, b) * M p' (E a b) p.2 q.2 := fun p' => apply_eq (M p') _ p.2 q.2
  simp only [e]
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    continuous_const.mul (hM a b _ _)

theorem trF_add (M N : QMap) : trF (M + N) = trF M + trF N := by
  simp [trF, Finset.sum_add_distrib]

theorem mp_trF (T : QMap) (m : ℕ) (τ F : Fin m → QM) (hτ : ∀ x, IsDensityMatrix (τ x))
    (hT : ∀ N, T N = ∑ x, (τ x * N).trace • F x) : trF T = ∑ x, ((F x).trace).re := by
  have eT : ∀ a b, T (E a b) = ∑ x, (τ x b a) • F x := by
    intro a b; rw [hT]; simp only [tr_E]
  simp only [trF, eT, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    Fin.sum_univ_two, ← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have ht := (hτ x).2
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at ht
  have : (τ x 0 0 * F x 0 0 + τ x 0 0 * F x 1 1 + (τ x 1 1 * F x 0 0 + τ x 1 1 * F x 1 1)) =
      (τ x 0 0 + τ x 1 1) * (F x 0 0 + F x 1 1) := by ring
  rw [this, ht, one_mul]

/-- coordinates of `N ↦ Tr(τ N) F` -/
def mpv (τ F : QM) : V := fun a b i j => τ b a * F i j

theorem ofco_mpv (τ F : QM) (N : QM) : ofco (mpv τ F) N = (τ * N).trace • F := by
  ext i j
  rw [ofco_apply]
  simp only [mpv, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem mpv_smul (τ F : QM) (c : ℝ) : mpv τ ((c : ℂ) • F) = c • mpv τ F := by
  ext a b i j; simp [mpv, Complex.real_smul]; ring

theorem mpv_cont : Continuous fun p : QM × QM => mpv p.1 p.2 := by
  refine continuous_pi fun a => continuous_pi fun b => continuous_pi fun i => continuous_pi fun j => ?_
  simp only [mpv]
  have h1 : Continuous fun p : QM × QM => p.1 b a := by fun_prop
  have h2 : Continuous fun p : QM × QM => p.2 i j := by fun_prop
  exact h1.mul h2

def Dn : Set QM := {τ | IsDensityMatrix τ}

theorem Dn_compact : IsCompact Dn := by
  classical
  have hcl : IsClosed Dn := by
    have : Dn = {ρ : QM | ρ.PosSemidef} ∩ {ρ : QM | ρ.trace = 1} := by
      ext ρ; simp [Dn, IsDensityMatrix]
    rw [this]
    exact GuanQinQDP.Dev.PureMember.isClosed_psd.inter (isClosed_eq (by fun_prop) continuous_const)
  have hbox : IsCompact (Set.univ.pi fun a : Qubit => Set.univ.pi fun b : Qubit =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun a => isCompact_univ_pi fun b => isCompact_closedBall _ _
  refine hbox.of_isClosed_subset hcl ?_
  intro ρ hρ a _ b _
  simpa using GuanQinQDP.Dev.PureMember.entry_le ρ hρ a b

/-- measure-and-prepare maps as a set of coordinates -/
def Mp : Set V := {v | IsMeasurePrepare (ofco v)}

theorem ofco_add_smul (v w : V) (a b : ℝ) (N : QM) :
    ofco (a • v + b • w) N = (a : ℂ) • ofco v N + (b : ℂ) • ofco w N := by
  ext i j
  simp only [ofco_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
    Complex.real_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem Mp_convex : Convex ℝ Mp := by
  intro v hv w hw a b ha hb hab
  obtain ⟨m, τ, F, hτ, hF, h1⟩ := hv
  obtain ⟨m', τ', F', hτ', hF', h2⟩ := hw
  refine ⟨m + m', Fin.append τ τ', Fin.append (fun x => (a : ℂ) • F x) (fun x => (b : ℂ) • F' x), ?_, ?_, ?_⟩
  · intro x
    refine Fin.addCases (fun y => ?_) (fun y => ?_) x <;> simp [hτ, hτ']
  · intro x
    refine Fin.addCases (fun y => ?_) (fun y => ?_) x
    · simpa using (hF y).smul (by exact_mod_cast ha)
    · simpa using (hF' y).smul (by exact_mod_cast hb)
  · intro N
    rw [ofco_add_smul, h1, h2, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Finset.smul_sum, smul_smul]
    congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_ <;> rw [mul_comm]

theorem psd_decomp (F : QM) (hF : F.PosSemidef) :
    ∃ G : QM, IsDensityMatrix G ∧ F = (((F.trace).re : ℝ) : ℂ) • G := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, F.trace = (t : ℂ) := by
    have := (Complex.nonneg_iff.mp hF.trace_nonneg).2
    exact ⟨F.trace.re, Complex.ext (by simp) (by simpa using this.symm)⟩
  have ht0 : 0 ≤ t := by
    have := hF.trace_nonneg
    rw [ht] at this
    exact_mod_cast this
  rw [ht, Complex.ofReal_re]
  by_cases h0 : t = 0
  · have hF0 : F = 0 := (hF.trace_eq_zero_iff).mp (by rw [ht, h0]; simp)
    refine ⟨E 0 0, ⟨?_, ?_⟩, ?_⟩
    · have := Matrix.posSemidef_vecMulVec_self_star (fun i : Qubit => if i = 0 then (1 : ℂ) else 0)
      convert this using 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E, Matrix.vecMulVec_apply]
    · simp [E, Matrix.trace_fin_two]
    · rw [hF0, h0]; simp
  · have hpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
    refine ⟨((1 / t : ℝ) : ℂ) • F, ⟨hF.smul (by exact_mod_cast (by positivity : (0:ℝ) ≤ 1 / t)), ?_⟩, ?_⟩
    · rw [Matrix.trace_smul, ht]
      simp only [smul_eq_mul, ← Complex.ofReal_mul]
      rw [one_div, inv_mul_cancel₀ hpos.ne']; simp
    · rw [smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel hpos.ne']; simp

theorem isCompact_hull {s : Set V} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  set d := Module.finrank ℝ V with hd
  let f : (n : ℕ) → (Fin n → ℝ) × (Fin n → V) → V := fun n p => ∑ i, p.1 i • p.2 i
  let K : (n : ℕ) → Set ((Fin n → ℝ) × (Fin n → V)) := fun n =>
    stdSimplex ℝ (Fin n) ×ˢ Set.univ.pi fun _ => s
  have hK : ∀ n, IsCompact (K n) := fun n => IsCompact.prod (isCompact_stdSimplex ℝ (Fin n)) (isCompact_univ_pi fun _ => hs)
  have hfc : ∀ n, Continuous (f n) := fun n => by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  have : convexHull ℝ s = ⋃ n ∈ Finset.range (d + 2), f n '' K n := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hx'⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard := hai.card_le_finrank_succ
      have hcard2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ d := Submodule.finrank_le _
      let e := Fintype.equivFin ι
      simp only [Set.mem_iUnion]
      refine ⟨Fintype.card ι, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans hcard (Nat.succ_le_succ hcard2))), (fun j => w (e.symm j), fun j => z (e.symm j)),
        ⟨⟨fun j => (hw _).le, ?_⟩, fun j _ => hz ⟨_, rfl⟩⟩, ?_⟩
      · rw [Equiv.sum_comp e.symm w]; exact hw1
      · show ∑ j, w (e.symm j) • z (e.symm j) = x
        rw [Equiv.sum_comp e.symm (fun i => w i • z i)]; exact hx'
    · intro x hx
      simp only [Set.mem_iUnion, Set.mem_image] at hx
      obtain ⟨n, _, p, ⟨hp1, hp2⟩, rfl⟩ := hx
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hp1.1 i) hp1.2
        (fun i _ => subset_convexHull ℝ s (hp2 i (Set.mem_univ i)))
  rw [this]
  exact (Finset.range (d + 2)).isCompact_biUnion fun n _ => (hK n).image (hfc n)

/-- the compact generating set of measure-and-prepare maps of total size `≤ B` -/
def Dset (B : ℝ) : Set V :=
  (fun p : QM × QM × ℝ => mpv p.1 (((p.2.2 : ℝ) : ℂ) • p.2.1)) '' (Dn ×ˢ Dn ×ˢ Set.Icc 0 B)

theorem Dset_compact (B : ℝ) : IsCompact (Dset B) := by
  refine ((Dn_compact.prod (Dn_compact.prod isCompact_Icc)).image ?_)
  have : Continuous fun p : QM × QM × ℝ => (p.1, ((p.2.2 : ℝ) : ℂ) • p.2.1) := by fun_prop
  exact mpv_cont.comp this

theorem Dset_sub (B : ℝ) : convexHull ℝ (Dset B) ⊆ Mp := by
  refine convexHull_min ?_ Mp_convex
  rintro _ ⟨⟨τ, G, t⟩, ⟨hτ, hG, ht⟩, rfl⟩
  refine ⟨1, fun _ => τ, fun _ => ((t : ℝ) : ℂ) • G, fun _ => hτ, fun _ => ?_, fun N => ?_⟩
  · exact hG.1.smul (by exact_mod_cast ht.1)
  · simp [ofco_mpv]

theorem mp_mem_hull (B : ℝ) (hB : 0 < B) (T : QMap) (hT : IsMeasurePrepare T) (hb : trF T ≤ B) :
    co T ∈ convexHull ℝ (Dset B) := by
  classical
  obtain ⟨m, τ, F, hτ, hF, hTe⟩ := hT
  set f : Fin m → ℝ := fun x => ((F x).trace).re with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => (Complex.nonneg_iff.mp (hF x).trace_nonneg).1
  have hsum : ∑ x, f x = trF T := (mp_trF T m τ F hτ hTe).symm
  have hfB : ∀ x, f x ≤ B := fun x => by
    have := Finset.single_le_sum (f := f) (fun j _ => hf0 j) (Finset.mem_univ x)
    linarith
  choose G hG hFG using fun x => psd_decomp (F x) (hF x)
  have hco : co T = ∑ x, mpv (τ x) (F x) := by
    ext a b i j
    simp only [co, hTe, tr_E, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mpv, Finset.sum_apply]
  have hzero : (0 : V) ∈ Dset B := ⟨(E 0 0, E 0 0, 0), ⟨(by
      refine ⟨?_, ?_⟩
      · have := Matrix.posSemidef_vecMulVec_self_star (fun i : Qubit => if i = 0 then (1 : ℂ) else 0)
        convert this using 1
        ext i j
        fin_cases i <;> fin_cases j <;> simp [E, Matrix.vecMulVec_apply]
      · simp [E, Matrix.trace_fin_two]), (by
      refine ⟨?_, ?_⟩
      · have := Matrix.posSemidef_vecMulVec_self_star (fun i : Qubit => if i = 0 then (1 : ℂ) else 0)
        convert this using 1
        ext i j
        fin_cases i <;> fin_cases j <;> simp [E, Matrix.vecMulVec_apply]
      · simp [E, Matrix.trace_fin_two]), by simp [hB.le]⟩, by
      ext a b i j; simp [mpv]⟩
  have hp : ∀ x, mpv (τ x) (((B : ℝ) : ℂ) • G x) ∈ Dset B := fun x =>
    ⟨(τ x, G x, B), ⟨hτ x, hG x, ⟨hB.le, le_rfl⟩⟩, rfl⟩
  let w : Option (Fin m) → ℝ := fun o => o.elim (1 - ∑ x, f x / B) (fun x => f x / B)
  let z : Option (Fin m) → V := fun o => o.elim 0 (fun x => mpv (τ x) (((B : ℝ) : ℂ) • G x))
  have hw0 : ∀ o, 0 ≤ w o := by
    intro o
    cases o with
    | none =>
      show 0 ≤ 1 - ∑ x, f x / B
      rw [← Finset.sum_div, hsum, sub_nonneg, div_le_one hB]; exact hb
    | some x => exact div_nonneg (hf0 x) hB.le
  have hw1 : ∑ o, w o = 1 := by
    rw [Fintype.sum_option]; simp [w]
  have hmem := (convex_convexHull ℝ (Dset B)).sum_mem (t := Finset.univ) (w := w) (z := z)
    (fun o _ => hw0 o) hw1 (fun o _ => by
      cases o with
      | none => exact subset_convexHull ℝ _ hzero
      | some x => exact subset_convexHull ℝ _ (hp x))
  convert hmem using 1
  rw [Fintype.sum_option, hco]
  simp only [w, z, Option.elim, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mpv_smul, smul_smul, hFG x, mpv_smul]
  show f x • _ = (f x / B * B) • _
  rw [div_mul_cancel₀ _ hB.ne']

theorem limit_core (Λ : QMap) (hcp : IsCompletelyPositive Λ) (g : ℝ)
    (h : ∀ ν : ℝ, 0 < ν → ν < 1 → SepSandwich (mix ν Λ) g) : SepSandwich Λ g := by
  have h' : ∀ ν : ℝ, 0 < ν → ν < 1 → ∃ T : QMap, IsMeasurePrepare T ∧ CPLe (mix ν Λ) T ∧
      CPLe T ((g : ℂ) • mix ν Λ) := h
  choose! T hT using h'
  set B : ℝ := |g| * (|trF Λ| + |trF repl|) + 1 with hB
  have hBpos : 0 < B := by positivity
  let ν : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hν0 : ∀ n, 0 < ν n := fun n => by positivity
  have hν1 : ∀ n, ν n < 1 := fun n => by
    simp only [ν]; rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hνt : Filter.Tendsto ν Filter.atTop (nhds 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine (this.comp (Filter.tendsto_add_atTop_nat 1)).congr fun n => ?_
    simp only [ν, Function.comp]; push_cast; ring_nf
  have hbd : ∀ n, trF (T (ν n)) ≤ B := by
    intro n
    have h2 := (cp_tests _ (hT (ν n) (hν0 n) (hν1 n)).2.2).1
    simp only [trF_sub, trF_smul] at h2
    have e : trF (mix (ν n) Λ) = (1 - ν n) * trF Λ + ν n / 2 * trF repl := by
      simp only [mix, trF_add, trF_smul]
    rw [e] at h2
    have h3 : g * ((1 - ν n) * trF Λ + ν n / 2 * trF repl) ≤ |g| * (|trF Λ| + |trF repl|) := by
      have a1 := hν0 n; have a2 := hν1 n
      calc _ ≤ |g * ((1 - ν n) * trF Λ + ν n / 2 * trF repl)| := le_abs_self _
        _ = |g| * |(1 - ν n) * trF Λ + ν n / 2 * trF repl| := abs_mul _ _
        _ ≤ |g| * (|trF Λ| + |trF repl|) := by
          gcongr
          calc _ ≤ |(1 - ν n) * trF Λ| + |ν n / 2 * trF repl| := abs_add_le _ _
            _ ≤ _ := by
              rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 - ν n), abs_of_pos (by positivity : 0 < ν n / 2)]
              nlinarith [abs_nonneg (trF Λ), abs_nonneg (trF repl)]
    linarith
  have hmem : ∀ n, co (T (ν n)) ∈ convexHull ℝ (Dset B) := fun n =>
    mp_mem_hull B hBpos _ (hT (ν n) (hν0 n) (hν1 n)).1 (hbd n)
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_hull (Dset_compact B)).tendsto_subseq hmem
  have hlim2 : Filter.Tendsto (fun n => (co (T (ν (φ n))), ν (φ n))) Filter.atTop (nhds (v, 0)) :=
    hlim.prodMk_nhds (hνt.comp hφ.tendsto_atTop)
  have c1 : IsClosed {p : V × ℝ | IsCompletelyPositive (ofco p.1 - mix p.2 Λ)} := by
    refine closed_cp (fun p : V × ℝ => ofco p.1 - mix p.2 Λ) fun a b i j => ?_
    simp only [LinearMap.sub_apply, mix, LinearMap.add_apply, LinearMap.smul_apply, ofco_E,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have c2 : IsClosed {p : V × ℝ | IsCompletelyPositive (((g : ℝ) : ℂ) • mix p.2 Λ - ofco p.1)} := by
    refine closed_cp (fun p : V × ℝ => ((g : ℝ) : ℂ) • mix p.2 Λ - ofco p.1) fun a b i j => ?_
    simp only [LinearMap.sub_apply, mix, LinearMap.add_apply, LinearMap.smul_apply, ofco_E,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have m0 : mix 0 Λ = Λ := by simp [mix]
  have r1 := c1.mem_of_tendsto hlim2 (Filter.Eventually.of_forall fun n => by
    show IsCompletelyPositive (ofco (co (T (ν (φ n)))) - mix (ν (φ n)) Λ)
    rw [ofco_co]; exact (hT _ (hν0 _) (hν1 _)).2.1)
  have r2 := c2.mem_of_tendsto hlim2 (Filter.Eventually.of_forall fun n => by
    show IsCompletelyPositive (((g : ℝ) : ℂ) • mix (ν (φ n)) Λ - ofco (co (T (ν (φ n)))))
    rw [ofco_co]; exact (hT _ (hν0 _) (hν1 _)).2.2)
  have r1' : IsCompletelyPositive (ofco v - mix 0 Λ) := r1
  have r2' : IsCompletelyPositive (((g : ℝ) : ℂ) • mix 0 Λ - ofco v) := r2
  rw [m0] at r1' r2'
  exact ⟨ofco v, Dset_sub B hv, r1', r2'⟩

/-! ### Quaternion matrices and the end of the sandwich argument -/

/-- the quaternion matrix `v₀ + v₁ (iσx) + v₂ (iσy) + v₃ (iσz)` -/
noncomputable def Qm (v : Fin 4 → ℝ) : QM :=
  !![(v 0 : ℂ) + (v 3 : ℂ) * Complex.I, (v 2 : ℂ) + (v 1 : ℂ) * Complex.I;
     -(v 2 : ℂ) + (v 1 : ℂ) * Complex.I, (v 0 : ℂ) - (v 3 : ℂ) * Complex.I]

theorem Qm_conj_mul (v : Fin 4 → ℝ) :
    (Qm v)ᴴ * Qm v = (((∑ i, (v i) ^ 2 : ℝ)) : ℂ) • (1 : QM) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [Qm, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, Matrix.conjTranspose_apply,
    Complex.ext_iff] <;> constructor <;> (try simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]) <;> ring

theorem Qm_mul_conj (v : Fin 4 → ℝ) :
    Qm v * (Qm v)ᴴ = (((∑ i, (v i) ^ 2 : ℝ)) : ℂ) • (1 : QM) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [Qm, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, Matrix.conjTranspose_apply,
    Complex.ext_iff] <;> constructor <;> (try simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]) <;> ring

theorem Qm_trace (v w : Fin 4 → ℝ) :
    ((Qm v)ᴴ * Qm w).trace = ((2 * ∑ i, v i * w i : ℝ) : ℂ) := by
  simp [Qm, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
    Matrix.conjTranspose_apply, Complex.ext_iff]
  constructor <;> ring


/-- the measure-and-prepare map with data `τ, F` -/
noncomputable def mpmap {m : ℕ} (τ F : Fin m → QM) : QMap where
  toFun N := ∑ x, (τ x * N).trace • F x
  map_add' N M := by simp [Matrix.mul_add, Matrix.trace_add, add_smul, Finset.sum_add_distrib]
  map_smul' c N := by simp [Matrix.mul_smul, Matrix.trace_smul, smul_smul, Finset.smul_sum]

theorem mpmap_apply {m : ℕ} (τ F : Fin m → QM) (N : QM) :
    mpmap τ F N = ∑ x, (τ x * N).trace • F x := rfl

theorem mpmap_mp {m : ℕ} (τ F : Fin m → QM) (hτ : ∀ x, IsDensityMatrix (τ x))
    (hF : ∀ x, (F x).PosSemidef) : IsMeasurePrepare (mpmap τ F) :=
  ⟨m, τ, F, hτ, hF, fun N => rfl⟩

theorem mp_add {T S : QMap} (hT : IsMeasurePrepare T) (hS : IsMeasurePrepare S) :
    IsMeasurePrepare (T + S) := by
  obtain ⟨m, τ, F, hτ, hF, h1⟩ := hT
  obtain ⟨m', τ', F', hτ', hF', h2⟩ := hS
  refine ⟨m + m', Fin.append τ τ', Fin.append F F', ?_, ?_, ?_⟩
  · intro x
    refine Fin.addCases (fun y => ?_) (fun y => ?_) x <;> simp [hτ, hτ']
  · intro x
    refine Fin.addCases (fun y => ?_) (fun y => ?_) x <;> simp [hF, hF']
  · intro N
    simp only [LinearMap.add_apply, h1, h2, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem mp_smul {T : QMap} (c : ℝ) (hc : 0 ≤ c) (hT : IsMeasurePrepare T) :
    IsMeasurePrepare ((c : ℂ) • T) := by
  obtain ⟨m, τ, F, hτ, hF, h1⟩ := hT
  refine ⟨m, τ, fun x => (c : ℂ) • F x, hτ, fun x => (hF x).smul (by exact_mod_cast hc), fun N => ?_⟩
  simp only [LinearMap.smul_apply, h1, Finset.smul_sum, smul_comm (c : ℂ)]

theorem invol_id (n N : QM) (hn : n * n = 1) (ht : n.trace = 0) :
    N + n * N * n = N.trace • (1 : QM) + (n * N).trace • n := by
  obtain ⟨x, y, z, w, rfl⟩ : ∃ a b c d, n = !![a, b; c, d] := ⟨_, _, _, _, Matrix.eta_fin_two n⟩
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, N = !![a, b; c, d] := ⟨_, _, _, _, Matrix.eta_fin_two N⟩
  have h1 : x * x + y * z = 1 := by
    have := congrFun (congrFun hn 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h2 : y * x + w * y = 0 := by
    have := congrFun (congrFun hn 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    linear_combination this
  have h3 : z * x + w * z = 0 := by
    have := congrFun (congrFun hn 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    linear_combination this
  have h4 : z * y + w * w = 1 := by
    have := congrFun (congrFun hn 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hw : w = -x := by
    have := ht; simp [Matrix.trace_fin_two] at this; linear_combination this
  subst hw
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]
  · linear_combination d * h1
  · linear_combination (-b) * h1
  · linear_combination (-c) * h1
  · linear_combination a * h1


theorem proj_psd (n : QM) (hh : nᴴ = n) (hn : n * n = 1) :
    (((1 : ℂ) / 2) • (1 + n)).PosSemidef := by
  set P : QM := ((1 : ℂ) / 2) • (1 + n) with hP
  have hPh : Pᴴ = P := by
    rw [hP, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hh]
    simp
  have hPP : P * P = P := by
    rw [hP, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hn]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.one_mul]
    ring
  have : P = Pᴴ * P := by rw [hPh, hPP]
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem Qm_unit (v : Fin 4 → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    (Qm v)ᴴ * Qm v = 1 ∧ Qm v * (Qm v)ᴴ = 1 := by
  rw [Qm_conj_mul, Qm_mul_conj, hv]; simp

theorem pair_mp (v w : Fin 4 → ℝ) (hv : ∑ i, v i ^ 2 = 1) (hw : ∑ i, w i ^ 2 = 1)
    (hvw : ∑ i, v i * w i = 0) :
    ∃ T : QMap, IsMeasurePrepare T ∧
      ∀ N, T N = ((1 : ℂ) / 2) • (Qm v * N * (Qm v)ᴴ + Qm w * N * (Qm w)ᴴ) := by
  obtain ⟨h1, h2⟩ := Qm_unit v hv
  obtain ⟨h3, h4⟩ := Qm_unit w hw
  set W := Qm v with hW
  set V := Wᴴ * Qm w with hV
  have hVw : W * V = Qm w := by rw [hV, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have hVh : Vᴴ = -V := by
    ext i j
    simp only [hV, hW, Qm]
    fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.ext_iff,
      Fin.sum_univ_four] at hvw ⊢ <;> constructor <;> nlinarith [hvw]
  have hVV : V * V = -1 := by
    have : Vᴴ * V = 1 := by
      rw [hV, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc W, h2, Matrix.one_mul, h3]
    rw [hVh] at this
    have h5 : -(V * V) = 1 := by simpa using this
    exact neg_eq_iff_eq_neg.mp h5
  have htr : V.trace = 0 := by
    rw [hV, hW, Qm_trace, hvw]; simp
  set n : QM := (-Complex.I) • V with hn
  have hnh : nᴴ = n := by
    rw [hn, Matrix.conjTranspose_smul, hVh]
    simp [Complex.star_def]
  have hnn : n * n = 1 := by
    rw [hn, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hVV]
    simp
  have hnt : n.trace = 0 := by rw [hn, Matrix.trace_smul, htr]; simp
  have hnh' : (-n)ᴴ = -n := by rw [Matrix.conjTranspose_neg, hnh]
  have hnn' : (-n) * (-n) = 1 := by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hnn]
  have hP1 := proj_psd n hnh hnn
  have hP2 := proj_psd (-n) hnh' hnn'
  let τ : Fin 2 → QM := ![((1 : ℂ) / 2) • (1 + n), ((1 : ℂ) / 2) • (1 + -n)]
  let F : Fin 2 → QM := fun x => W * τ x * Wᴴ
  have hτ : ∀ x, IsDensityMatrix (τ x) := by
    intro x
    fin_cases x
    · refine ⟨hP1, ?_⟩
      simp [τ, Matrix.trace_smul, Matrix.trace_add, hnt]
    · refine ⟨hP2, ?_⟩
      simp [τ, Matrix.trace_smul, Matrix.trace_add, hnt]
  have hF : ∀ x, (F x).PosSemidef := by
    intro x
    fin_cases x
    · exact hP1.mul_mul_conjTranspose_same W
    · exact hP2.mul_mul_conjTranspose_same W
  refine ⟨mpmap τ F, mpmap_mp τ F hτ hF, fun N => ?_⟩
  have key : ∑ x, (τ x * N).trace • τ x = ((1 : ℂ) / 2) • (N + n * N * n) := by
    rw [invol_id n N hnn hnt]
    simp only [Fin.sum_univ_two, τ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.smul_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_neg, smul_eq_mul]
    module
  rw [mpmap_apply]
  have e2 : Qm w * N * (Qm w)ᴴ = W * (n * N * n) * Wᴴ := by
    rw [← hVw, Matrix.conjTranspose_mul, hVh]
    have : V = Complex.I • n := by rw [hn, smul_smul]; simp
    rw [this]
    simp only [Matrix.conjTranspose_smul, hnh, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp [Complex.star_def]
    rw [smul_smul, Complex.I_mul_I, neg_smul, neg_neg, one_smul]
    simp [Matrix.mul_assoc]
  have e3 : ∑ x, (τ x * N).trace • F x = W * (∑ x, (τ x * N).trace • τ x) * Wᴴ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [F, Matrix.mul_smul, Matrix.smul_mul]
  rw [e3, key, e2]
  simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem oct (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : 2 * a ≤ a + b + c + d) (h2 : 2 * b ≤ a + b + c + d) (h3 : 2 * c ≤ a + b + c + d)
    (h4 : 2 * d ≤ a + b + c + d) :
    ∃ x01 x02 x03 x12 x13 x23 : ℝ, 0 ≤ x01 ∧ 0 ≤ x02 ∧ 0 ≤ x03 ∧ 0 ≤ x12 ∧ 0 ≤ x13 ∧ 0 ≤ x23 ∧
      a = x01 + x02 + x03 ∧ b = x01 + x12 + x13 ∧ c = x02 + x12 + x23 ∧ d = x03 + x13 + x23 := by
  set t1 := a + b - c - d with ht1
  set t2 := a + c - b - d with ht2
  set t3 := a + d - b - c with ht3
  have hu : |t1| + |t2| + |t3| ≤ a + b + c + d := by
    rcases abs_cases t1 with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases t2 with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
      rcases abs_cases t3 with ⟨e3, _⟩ | ⟨e3, _⟩ <;> rw [e1, e2, e3] <;> simp only [ht1, ht2, ht3] <;> linarith
  set u := (a + b + c + d - |t1| - |t2| - |t3|) / 6 with hu'
  have hu0 : 0 ≤ u := by rw [hu']; linarith
  have p1 := abs_nonneg t1
  have p2 := abs_nonneg t2
  have p3 := abs_nonneg t3
  have q1 := neg_abs_le t1
  have q2 := neg_abs_le t2
  have q3 := neg_abs_le t3
  have r1 := le_abs_self t1
  have r2 := le_abs_self t2
  have r3 := le_abs_self t3
  refine ⟨((|t1| + t1) / 2 + u) / 2, ((|t2| + t2) / 2 + u) / 2, ((|t3| + t3) / 2 + u) / 2,
    ((|t3| - t3) / 2 + u) / 2, ((|t2| - t2) / 2 + u) / 2, ((|t1| - t1) / 2 + u) / 2, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩ <;> simp only [hu', ht1, ht2, ht3] at * <;> linarith

/-- the weighted Kraus map with unitary quaternion operators `Qm (vk k)` -/
theorem wsum_mp (vk : Fin 4 → Fin 4 → ℝ) (hv : ∀ k, ∑ i, vk k i ^ 2 = 1)
    (ho : ∀ j k, j ≠ k → ∑ i, vk j i * vk k i = 0) (s : Fin 4 → ℝ) (hs : ∀ k, 0 ≤ s k)
    (hh : ∀ k, 2 * s k ≤ s 0 + s 1 + s 2 + s 3) :
    ∃ T : QMap, IsMeasurePrepare T ∧
      ∀ N, T N = ∑ k, (s k : ℂ) • (Qm (vk k) * N * (Qm (vk k))ᴴ) := by
  obtain ⟨x01, x02, x03, x12, x13, x23, g01, g02, g03, g12, g13, g23, e0, e1, e2, e3⟩ :=
    oct (s 0) (s 1) (s 2) (s 3) (hs 0) (hs 1) (hs 2) (hs 3) (hh 0) (hh 1) (hh 2) (hh 3)
  have P : ∀ i j : Fin 4, i ≠ j → ∃ T : QMap, IsMeasurePrepare T ∧
      ∀ N, T N = ((1 : ℂ) / 2) • (Qm (vk i) * N * (Qm (vk i))ᴴ + Qm (vk j) * N * (Qm (vk j))ᴴ) :=
    fun i j hij => pair_mp _ _ (hv i) (hv j) (ho i j hij)
  obtain ⟨T01, m01, a01⟩ := P 0 1 (by decide)
  obtain ⟨T02, m02, a02⟩ := P 0 2 (by decide)
  obtain ⟨T03, m03, a03⟩ := P 0 3 (by decide)
  obtain ⟨T12, m12, a12⟩ := P 1 2 (by decide)
  obtain ⟨T13, m13, a13⟩ := P 1 3 (by decide)
  obtain ⟨T23, m23, a23⟩ := P 2 3 (by decide)
  refine ⟨((2 * x01 : ℝ) : ℂ) • T01 + ((2 * x02 : ℝ) : ℂ) • T02 + ((2 * x03 : ℝ) : ℂ) • T03 +
    ((2 * x12 : ℝ) : ℂ) • T12 + ((2 * x13 : ℝ) : ℂ) • T13 + ((2 * x23 : ℝ) : ℂ) • T23, ?_, fun N => ?_⟩
  · exact mp_add (mp_add (mp_add (mp_add (mp_add (mp_smul _ (by linarith) m01)
      (mp_smul _ (by linarith) m02)) (mp_smul _ (by linarith) m03)) (mp_smul _ (by linarith) m12))
      (mp_smul _ (by linarith) m13)) (mp_smul _ (by linarith) m23)
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, a01, a02, a03, a12, a13, a23, Fin.sum_univ_four]
    have c0 : (s 0 : ℂ) = x01 + x02 + x03 := by exact_mod_cast e0
    have c1 : (s 1 : ℂ) = x01 + x12 + x13 := by exact_mod_cast e1
    have c2 : (s 2 : ℂ) = x02 + x12 + x23 := by exact_mod_cast e2
    have c3 : (s 3 : ℂ) = x03 + x13 + x23 := by exact_mod_cast e3
    rw [c0, c1, c2, c3]
    push_cast
    module


/-- Pauli family `1, σx, σy, σz` -/
noncomputable def pa : Fin 4 → QM := ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

theorem pa_id (V : QM) :
    ∑ μ, (pa μ * V * pa μ * Vᴴ).trace = 2 * V.trace * (Vᴴ).trace := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, V = !![a, b; c, d] := ⟨_, _, _, _, Matrix.eta_fin_two V⟩
  simp [pa, Fin.sum_univ_four, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
    Matrix.conjTranspose_apply]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem tr_bound (U X : QM) (hh : Uᴴ = U) (hU : U * U = 1) (ht : U.trace = 0) (s : ℝ)
    (h1 : (s • (1 : QM) - X).PosSemidef) (h2 : (s • (1 : QM) + X).PosSemidef) :
    (U * X).trace.re ≤ 2 * s := by
  have p1 := proj_psd U hh hU
  have hh' : (-U)ᴴ = -U := by rw [Matrix.conjTranspose_neg, hh]
  have hU' : (-U) * (-U) = 1 := by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hU]
  have p2 := proj_psd (-U) hh' hU'
  have a1 := trace_mul_nonneg' _ _ p1 h1
  have a2 := trace_mul_nonneg' _ _ p2 h2
  have a1' := (Complex.nonneg_iff.mp a1).1
  have a2' := (Complex.nonneg_iff.mp a2).1
  simp only [Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_add, Matrix.mul_smul, Matrix.trace_one, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul,
    Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg, ht, smul_eq_mul, Complex.add_re,
    Complex.sub_re, Complex.mul_re, Complex.neg_re] at a1' a2' ⊢
  simp [Matrix.trace_fin_two] at a1' a2' ⊢
  linarith


theorem pa_props (μ : Fin 4) (hμ : μ ≠ 0) : (pa μ)ᴴ = pa μ ∧ pa μ * pa μ = 1 ∧ (pa μ).trace = 0 := by
  fin_cases μ
  · exact absurd rfl hμ
  all_goals
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pa, Matrix.conjTranspose_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pa, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [pa, Matrix.trace_fin_two]

theorem conj_tr (P W Y : QM) : (P * (Wᴴ * Y * W)).trace = ((W * P * Wᴴ) * Y).trace := by
  calc (P * (Wᴴ * Y * W)).trace = ((P * Wᴴ * Y) * W).trace := by simp [Matrix.mul_assoc]
    _ = (W * (P * Wᴴ * Y)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp [Matrix.mul_assoc]

theorem weight_bound (vk : Fin 4 → Fin 4 → ℝ) (hv : ∀ k, ∑ i, vk k i ^ 2 = 1)
    (ho : ∀ j k, j ≠ k → ∑ i, vk j i * vk k i = 0) (d : Fin 4 → ℝ) (Λ : QMap)
    (hΛ : ∀ N, Λ N = ∑ k, (d k : ℂ) • (Qm (vk k) * N * (Qm (vk k))ᴴ)) (hu : Λ 1 = 1) (s : ℝ)
    (hD : ∀ u : QM, uᴴ = u → u * u = 1 → u.trace = 0 →
      (s • (1 : QM) - Λ u).PosSemidef ∧ (s • (1 : QM) + Λ u).PosSemidef) (j : Fin 4) :
    8 * d j ≤ 2 + 6 * s := by
  obtain ⟨h1, h2⟩ := Qm_unit (vk j) (hv j)
  set W := Qm (vk j) with hW
  have hsum : ∑ μ, (pa μ * (Wᴴ * Λ (pa μ) * W)).trace = ((8 * d j : ℝ) : ℂ) := by
    have e1 : ∀ μ, (pa μ * (Wᴴ * Λ (pa μ) * W)).trace =
        ∑ k, (d k : ℂ) * (pa μ * (Wᴴ * Qm (vk k) * pa μ * (Wᴴ * Qm (vk k))ᴴ)).trace := by
      intro μ
      rw [hΛ, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      congr 2
      simp [Matrix.mul_assoc]
    simp only [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ k, ∑ μ, (d k : ℂ) * (pa μ * (Wᴴ * Qm (vk k) * pa μ * (Wᴴ * Qm (vk k))ᴴ)).trace =
        (d k : ℂ) * (2 * (Wᴴ * Qm (vk k)).trace * ((Wᴴ * Qm (vk k))ᴴ).trace) := by
      intro k
      rw [← Finset.mul_sum, ← pa_id]
      congr 1
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp [Matrix.mul_assoc]
    simp only [e2]
    rw [Finset.sum_eq_single j]
    · rw [show Wᴴ * Qm (vk j) = 1 from h1]
      simp [Matrix.trace_fin_two]
      ring
    · intro k _ hk
      rw [hW, Qm_trace, ho j k (Ne.symm hk)]; simp
    · simp
  have hre := congrArg Complex.re hsum
  rw [Complex.ofReal_re] at hre
  rw [Fin.sum_univ_four] at hre
  have t0 : (pa 0 * (Wᴴ * Λ (pa 0) * W)).trace = 2 := by
    have : pa 0 = 1 := rfl
    rw [this, hu, Matrix.one_mul, Matrix.mul_one, h1]
    simp [Matrix.trace_fin_two]
  have tk : ∀ μ : Fin 4, μ ≠ 0 → (pa μ * (Wᴴ * Λ (pa μ) * W)).trace.re ≤ 2 * s := by
    intro μ hμ
    obtain ⟨p1, p2, p3⟩ := pa_props μ hμ
    rw [conj_tr]
    refine tr_bound _ _ ?_ ?_ ?_ s (hD _ p1 p2 p3).1 (hD _ p1 p2 p3).2
    · simp [Matrix.conjTranspose_mul, p1, Matrix.mul_assoc]
    · calc (W * pa μ * Wᴴ) * (W * pa μ * Wᴴ) = W * (pa μ * (Wᴴ * W) * pa μ) * Wᴴ := by
            simp [Matrix.mul_assoc]
        _ = 1 := by rw [h1, Matrix.mul_one, p2, Matrix.mul_one, h2]
    · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul, p3]
  have a1 := tk 1 (by decide)
  have a2 := tk 2 (by decide)
  have a3 := tk 3 (by decide)
  rw [t0] at hre
  simp only [Complex.add_re] at hre
  norm_num at hre
  linarith


noncomputable def wk (vk : Fin 4 → Fin 4 → ℝ) (c : Fin 4 → ℝ) : QMap :=
  kraus (fun k => ((Real.sqrt (c k) : ℝ) : ℂ) • Qm (vk k))

theorem wk_apply (vk : Fin 4 → Fin 4 → ℝ) (c : Fin 4 → ℝ) (hc : ∀ k, 0 ≤ c k) (N : QM) :
    wk vk c N = ∑ k, (c k : ℂ) • (Qm (vk k) * N * (Qm (vk k))ᴴ) := by
  rw [wk, kraus_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hc k)]

theorem wk_cp (vk : Fin 4 → Fin 4 → ℝ) (c : Fin 4 → ℝ) : IsCompletelyPositive (wk vk c) :=
  kraus_cp _

theorem sw_core (vk : Fin 4 → Fin 4 → ℝ) (hv : ∀ k, ∑ i, vk k i ^ 2 = 1)
    (ho : ∀ j k, j ≠ k → ∑ i, vk j i * vk k i = 0) (d : Fin 4 → ℝ) (hd : ∀ k, 0 ≤ d k) (Λ : QMap)
    (hΛ : ∀ N, Λ N = ∑ k, (d k : ℂ) • (Qm (vk k) * N * (Qm (vk k))ᴴ)) (hu : Λ 1 = 1) (s g : ℝ)
    (hs1 : s < 1) (hg1 : 1 ≤ g) (hg2 : 1 + 3 * s ≤ g * (3 - 3 * s))
    (hD : ∀ u : QM, uᴴ = u → u * u = 1 → u.trace = 0 →
      (s • (1 : QM) - Λ u).PosSemidef ∧ (s • (1 : QM) + Λ u).PosSemidef) :
    SepSandwich Λ g := by
  have hdsum : ∑ k, d k = 1 := by
    have e : ∀ k, (d k : ℂ) • (Qm (vk k) * (1 : QM) * (Qm (vk k))ᴴ) = (d k : ℂ) • (1 : QM) := by
      intro k; rw [Matrix.mul_one, (Qm_unit _ (hv k)).2]
    have h := congrFun (congrFun hu 0) 0
    rw [hΛ, Finset.sum_congr rfl (fun k _ => e k)] at h
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    have h' : ((∑ k, d k : ℝ) : ℂ) = 1 := by push_cast; exact h
    exact_mod_cast h'
  have hb : ∀ j, d j ≤ (1 + 3 * s) / 4 := fun j => by
    have := weight_bound vk hv ho d Λ hΛ hu s hD j
    linarith
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ d ⟨0, Finset.mem_univ _⟩
  set p := d j0 with hp
  have hp1 : p < 1 := by have := hb j0; linarith
  have hp0 : 0 ≤ p := hd j0
  have hothers : ∀ k, k ≠ j0 → d k ≤ 1 - p := by
    intro k hk
    have : p + d k ≤ ∑ l, d l := by
      rw [← Finset.sum_pair (f := d) (Ne.symm hk)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ => hd l)
    linarith
  obtain ⟨t, ht1, htg, htp, htk⟩ : ∃ t : ℝ, 1 ≤ t ∧ t ≤ g ∧ p ≤ t * (1 - p) ∧
      ∀ k, k ≠ j0 → 2 * t * d k ≤ p + t * (1 - p) := by
    by_cases hc : p ≤ 1 / 2
    · refine ⟨1, le_rfl, hg1, by linarith, fun k hk => ?_⟩
      have := hj0 k (Finset.mem_univ k)
      linarith
    · push Not at hc
      have h1p : 0 < 1 - p := by linarith
      refine ⟨p / (1 - p), ?_, ?_, ?_, fun k hk => ?_⟩
      · rw [le_div_iff₀ h1p]; linarith
      · rw [div_le_iff₀ h1p]
        have := hb j0
        nlinarith
      · rw [div_mul_cancel₀ _ h1p.ne']
      · have e : p / (1 - p) * (1 - p) = p := div_mul_cancel₀ _ h1p.ne'
        have := hothers k hk
        have h3 : p / (1 - p) * d k ≤ p / (1 - p) * (1 - p) := by
          gcongr
        nlinarith
  let sk : Fin 4 → ℝ := fun k => if k = j0 then p else t * d k
  have hsk0 : ∀ k, 0 ≤ sk k := fun k => by
    simp only [sk]; split_ifs
    · exact hp0
    · exact mul_nonneg (by linarith) (hd k)
  have hsum : ∑ k, sk k = p + t * (1 - p) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
    have e1 : sk j0 = p := by simp [sk]
    have e2 : ∑ k ∈ Finset.univ.erase j0, sk k = ∑ k ∈ Finset.univ.erase j0, t * d k :=
      Finset.sum_congr rfl fun k hk => by simp [sk, Finset.ne_of_mem_erase hk]
    have e3 : ∑ k ∈ Finset.univ.erase j0, d k = 1 - p := by
      have := Finset.add_sum_erase Finset.univ d (Finset.mem_univ j0)
      linarith
    rw [e1, e2, ← Finset.mul_sum, e3]
  have hhalf : ∀ k, 2 * sk k ≤ sk 0 + sk 1 + sk 2 + sk 3 := by
    intro k
    have : sk 0 + sk 1 + sk 2 + sk 3 = p + t * (1 - p) := by rw [← hsum, Fin.sum_univ_four]
    rw [this]
    by_cases hk : k = j0
    · subst hk; simp only [sk, if_true]; linarith
    · simp only [sk, hk, if_false]; have := htk k hk; linarith
  obtain ⟨T, hT, hTe⟩ := wsum_mp vk hv ho sk hsk0 hhalf
  refine ⟨T, hT, ?_, ?_⟩
  · -- T - Λ
    have e : T - Λ = wk vk (fun k => sk k - d k) := by
      ext N : 1
      rw [LinearMap.sub_apply, hTe, hΛ, wk_apply vk _ (fun k => ?_)]
      · rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast
        rw [sub_smul]
      · simp only [sk]; split_ifs with h
        · have := hj0 k (Finset.mem_univ k); linarith
        · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (hd k)]
    show IsCompletelyPositive (T - Λ)
    rw [e]; exact wk_cp _ _
  · have e : ((g : ℝ) : ℂ) • Λ - T = wk vk (fun k => g * d k - sk k) := by
      ext N : 1
      rw [LinearMap.sub_apply, LinearMap.smul_apply, hTe, hΛ, wk_apply vk _ (fun k => ?_)]
      · rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast
        rw [sub_smul, smul_smul]
      · simp only [sk]; split_ifs with h
        · have hk : d k = p := by rw [h]
          nlinarith [mul_nonneg (sub_nonneg.mpr hg1) hp0]
        · nlinarith [mul_nonneg (sub_nonneg.mpr htg) (hd k)]
    show IsCompletelyPositive (((g : ℝ) : ℂ) • Λ - T)
    rw [e]; exact wk_cp _ _


/-! ### CP maps are Kraus maps -/

theorem kraus_E (K : Fin 2 × Qubit → QM) (a b i j : Qubit) :
    kraus K (E a b) i j = ∑ r, K r i a * star (K r j b) := by
  rw [kraus_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, E, Matrix.of_apply]
  simp [Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp

theorem cp_kraus (Λ : QMap) (hΛ : IsCompletelyPositive Λ) :
    ∃ K : Fin 2 × Qubit → QM, ∀ N, Λ N = ∑ r, K r * N * (K r)ᴴ := by
  have hJ := hΛ 2 Om Om_psd
  obtain ⟨B, hB⟩ := GuanQinQDP.Dev.Reach.factor _ hJ
  refine ⟨fun r => Matrix.of fun i a => star (B r (a, i)), fun N => ?_⟩
  have h2 : Λ = kraus (fun r => Matrix.of fun i a => star (B r (a, i))) := by
    ext N : 1
    ext i j
    rw [apply_eq Λ N i j, apply_eq (kraus _) N i j]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [kraus_E, ← choi_entry Λ a b i j, hB]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [h2, kraus_apply]


/-! ### The spin flip `sf N = adj(N)^†` -/

/-- `σ_y N̄ σ_y = adj(N)ᴴ` for `2 × 2` matrices -/
def sf (N : QM) : QM := !![star (N 1 1), -star (N 1 0); -star (N 0 1), star (N 0 0)]

theorem sf_add (A B : QM) : sf (A + B) = sf A + sf B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sf] <;> ring

theorem sf_neg (A : QM) : sf (-A) = -sf A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sf]

theorem sf_smul (c : ℂ) (A : QM) : sf (c • A) = star c • sf A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sf]

theorem sf_one : sf (1 : QM) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sf]

theorem sf_sf (A : QM) : sf (sf A) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sf]

theorem sf_mul (A B : QM) : sf (A * B) = sf A * sf B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sf, Matrix.mul_apply, Fin.sum_univ_two, star_add, star_mul'] <;> ring

theorem sf_conjT (A : QM) : sf Aᴴ = (sf A)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sf, Matrix.conjTranspose_apply]

theorem sf_herm (M : QM) (hh : Mᴴ = M) (ht : M.trace = 0) : sf M = -M := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, M = !![a, b; c, d] := ⟨_, _, _, _, Matrix.eta_fin_two M⟩
  have h00 := congrFun (congrFun hh 0) 0
  have h01 := congrFun (congrFun hh 0) 1
  have h11 := congrFun (congrFun hh 1) 1
  simp [Matrix.conjTranspose_apply] at h00 h01 h11
  simp [Matrix.trace_fin_two] at ht
  have hd : d = -a := by linear_combination ht
  subst hd
  have hb : star b = c := by rw [← h01]; simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sf, h00, h01, hb]


theorem sf_eq (Λ : QMap) (hh : ∀ N, (Λ N)ᴴ = Λ Nᴴ) (hu : Λ 1 = 1) (htp : ∀ N, (Λ N).trace = N.trace)
    (N : QM) : Λ N = sf (Λ (sf N)) := by
  have hM : ∀ k : Fin 4, k ≠ 0 → sf (Λ (pa k)) = -Λ (pa k) := by
    intro k hk
    obtain ⟨p1, p2, p3⟩ := pa_props k hk
    refine sf_herm _ ?_ (by rw [htp, p3])
    rw [hh, p1]
  have hP : ∀ k : Fin 4, k ≠ 0 → sf (pa k) = -pa k := by
    intro k hk
    obtain ⟨p1, p2, p3⟩ := pa_props k hk
    exact sf_herm _ p1 p3
  obtain ⟨e, f, g, h, rfl⟩ : ∃ a b c d, N = !![a, b; c, d] := ⟨_, _, _, _, Matrix.eta_fin_two N⟩
  set c0 : ℂ := (e + h) / 2
  set c1 : ℂ := (f + g) / 2
  set c2 : ℂ := Complex.I * (f - g) / 2
  set c3 : ℂ := (e - h) / 2
  have hN : !![e, f; g, h] = c0 • (1 : QM) + c1 • pa 1 + c2 • pa 2 + c3 • pa 3 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pa, c0, c1, c2, c3] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have hp0 : pa 0 = 1 := rfl
  rw [hN]
  simp only [sf_add, sf_smul, sf_one, hP 1 (by decide), hP 2 (by decide), hP 3 (by decide), map_add,
    map_smul, hu, sf_neg, map_neg, hM 1 (by decide), hM 2 (by decide), hM 3 (by decide),
    star_star]
  simp only [smul_neg, neg_neg]


/-- real and imaginary quaternion coordinates of a `2 × 2` matrix -/
noncomputable def xK (K : QM) : Fin 4 → ℝ :=
  ![(K 0 0 + K 1 1).re / 2, (K 0 1 + K 1 0).im / 2, (K 0 1 - K 1 0).re / 2, (K 0 0 - K 1 1).im / 2]

noncomputable def yK (K : QM) : Fin 4 → ℝ :=
  ![(K 0 0 + K 1 1).im / 2, -(K 0 1 + K 1 0).re / 2, (K 0 1 - K 1 0).im / 2, (K 1 1 - K 0 0).re / 2]

theorem K_dec (K : QM) : K = Qm (xK K) + Complex.I • Qm (yK K) ∧
    sf K = Qm (xK K) - Complex.I • Qm (yK K) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, K = !![a, b; c, d] := ⟨_, _, _, _, Matrix.eta_fin_two K⟩
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Qm, xK, yK, sf, Complex.ext_iff] <;> ring_nf <;> simp

theorem pair_exp (X Y N : QM) :
    (X + Complex.I • Y) * N * (X + Complex.I • Y)ᴴ + (X - Complex.I • Y) * N * (X - Complex.I • Y)ᴴ =
      (2 : ℂ) • (X * N * Xᴴ + Y * N * Yᴴ) := by
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_I, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_neg, neg_mul, Complex.I_mul_I, neg_neg, neg_smul,
    one_smul, smul_add]
  match_scalars <;> first | ring1 | linear_combination (-1 : ℂ) * Complex.I_sq | linear_combination Complex.I_sq

theorem sfH_sum {ι : Type*} (s : Finset ι) (f : ι → QM) : sf (∑ i ∈ s, f i) = ∑ i ∈ s, sf (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : sf (0 : QM) = 0 := by simpa using sf_smul 0 (0 : QM)
    simp [this]
  | insert a s ha ih => rw [Finset.sum_insert ha, sf_add, ih, Finset.sum_insert ha]

theorem real_kraus (Λ : QMap) (K : Fin 2 × Qubit → QM) (hK : ∀ N, Λ N = ∑ r, K r * N * (K r)ᴴ)
    (hu : Λ 1 = 1) (htp : ∀ N, (Λ N).trace = N.trace) (N : QM) :
    Λ N = ∑ r, (Qm (xK (K r)) * N * (Qm (xK (K r)))ᴴ + Qm (yK (K r)) * N * (Qm (yK (K r)))ᴴ) := by
  have hh : ∀ N, (Λ N)ᴴ = Λ Nᴴ := by
    intro N
    rw [hK, hK, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have e1 := sf_eq Λ hh hu htp N
  have e2 : Λ N = ∑ r, sf (K r) * N * (sf (K r))ᴴ := by
    rw [e1, hK, sfH_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sf_mul, sf_mul, sf_sf, sf_conjT]
  have e3 : (2 : ℂ) • Λ N = ∑ r, (2 : ℂ) • (Qm (xK (K r)) * N * (Qm (xK (K r)))ᴴ +
      Qm (yK (K r)) * N * (Qm (yK (K r)))ᴴ) := by
    have : (2 : ℂ) • Λ N = Λ N + Λ N := by rw [two_smul]
    rw [this]
    nth_rewrite 1 [hK]
    rw [e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← pair_exp]
    obtain ⟨h1, h2⟩ := K_dec (K r)
    rw [← h1, ← h2]
  rw [← Finset.smul_sum] at e3
  exact smul_right_injective _ (two_ne_zero) e3


theorem Qm_lin (v : Fin 4 → ℝ) : Qm v = ∑ i, (v i : ℂ) • Qm (Pi.single i 1) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Qm, Fin.sum_univ_four, Pi.single_apply, Complex.ext_iff]

theorem Qm_bil (v w : Fin 4 → ℝ) (N : QM) :
    Qm v * N * (Qm w)ᴴ = ∑ i, ∑ j, ((v i * w j : ℝ) : ℂ) •
      (Qm (Pi.single i 1) * N * (Qm (Pi.single j 1))ᴴ) := by
  conv_lhs => rw [Qm_lin v, Qm_lin w]
  rw [Matrix.conjTranspose_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.conj_ofReal]
  push_cast
  rw [mul_comm]

theorem frame (Λ : QMap) (hcp : IsCompletelyPositive Λ) (hu : Λ 1 = 1)
    (htp : ∀ N, (Λ N).trace = N.trace) :
    ∃ (vk : Fin 4 → Fin 4 → ℝ) (d : Fin 4 → ℝ), (∀ k, 0 ≤ d k) ∧ (∀ k, ∑ i, vk k i ^ 2 = 1) ∧
      (∀ j k, j ≠ k → ∑ i, vk j i * vk k i = 0) ∧
      ∀ N, Λ N = ∑ k, (d k : ℂ) • (Qm (vk k) * N * (Qm (vk k))ᴴ) := by
  obtain ⟨K, hK⟩ := cp_kraus Λ hcp
  have hR := real_kraus Λ K hK hu htp
  set X : Fin 2 × Qubit → Fin 4 → ℝ := fun r => xK (K r) with hX
  set Y : Fin 2 × Qubit → Fin 4 → ℝ := fun r => yK (K r) with hY
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => ∑ r, (X r i * X r j + Y r i * Y r j)
  have hA : A.PosSemidef := by
    have : A = ∑ r, (Matrix.vecMulVec (X r) (star (X r)) + Matrix.vecMulVec (Y r) (star (Y r))) := by
      ext i j; simp [A, Matrix.vecMulVec_apply, Matrix.sum_apply, Matrix.add_apply]
    rw [this]
    exact Matrix.posSemidef_sum _ fun r _ =>
      (Matrix.posSemidef_vecMulVec_self_star _).add (Matrix.posSemidef_vecMulVec_self_star _)
  have hH := hA.isHermitian
  obtain ⟨U, hU1, hU2, hs⟩ : ∃ U : Matrix (Fin 4) (Fin 4) ℝ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      A = U * Matrix.diagonal (fun i => hH.eigenvalues i) * Uᴴ := by
    refine ⟨(hH.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ), ?_, ?_, ?_⟩
    · exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
    · exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
    · have := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      rw [Matrix.star_eq_conjTranspose] at this
      simpa using this
  have hAe : ∀ i j, A i j = ∑ k, U i k * hH.eigenvalues k * U j k := by
    intro i j
    have e := congrFun (congrFun hs i) j
    rw [e]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  refine ⟨fun k i => U i k, hH.eigenvalues, fun k => hA.eigenvalues_nonneg k, ?_, ?_, ?_⟩
  · intro k
    have := congrFun (congrFun hU1 k) k
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, sq] using this
  · intro j k hjk
    have := congrFun (congrFun hU1 j) k
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hjk] using this
  · intro N
    rw [hR]
    set B : Fin 4 → Fin 4 → QM := fun i j =>
      Qm (Pi.single i 1) * N * (Qm (Pi.single j 1))ᴴ with hB
    have l1 : ∀ r, Qm (X r) * N * (Qm (X r))ᴴ + Qm (Y r) * N * (Qm (Y r))ᴴ =
        ∑ i, ∑ j, ((X r i * X r j + Y r i * Y r j : ℝ) : ℂ) • B i j := by
      intro r
      rw [Qm_bil, Qm_bil, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      rw [add_smul]
    have l2 : ∑ r, (Qm (X r) * N * (Qm (X r))ᴴ + Qm (Y r) * N * (Qm (Y r))ᴴ) =
        ∑ i, ∑ j, ((A i j : ℝ) : ℂ) • B i j := by
      simp only [l1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_smul]
      simp only [A, Matrix.of_apply]
      push_cast
      rfl
    have l3 : ∑ k, ((hH.eigenvalues k : ℝ) : ℂ) • (Qm (fun i => U i k) * N * (Qm (fun i => U i k))ᴴ) =
        ∑ i, ∑ j, ((A i j : ℝ) : ℂ) • B i j := by
      have e : ∀ k, Qm (fun i => U i k) * N * (Qm (fun i => U i k))ᴴ =
          ∑ i, ∑ j, ((U i k * U j k : ℝ) : ℂ) • B i j := fun k => Qm_bil _ _ N
      simp only [e, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hAe i j]
      push_cast
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      ring
    rw [l2, l3]


theorem sw_tp (Λ : QMap) (hcp : IsCompletelyPositive Λ) (hu : Λ 1 = 1)
    (htp : ∀ N, (Λ N).trace = N.trace) (s g : ℝ) (hs1 : s < 1) (hg1 : 1 ≤ g)
    (hg2 : 1 + 3 * s ≤ g * (3 - 3 * s))
    (hD : ∀ u : QM, uᴴ = u → u * u = 1 → u.trace = 0 →
      (s • (1 : QM) - Λ u).PosSemidef ∧ (s • (1 : QM) + Λ u).PosSemidef) : SepSandwich Λ g := by
  obtain ⟨vk, d, hd, hv, ho, hΛ⟩ := frame Λ hcp hu htp
  exact sw_core vk hv ho d hd Λ hΛ hu s g hs1 hg1 hg2 hD

/-! ### Twisting -/

/-- `N ↦ A Λ(B N Bᴴ) Aᴴ` -/
noncomputable def twist (A B : QM) (Λ : QMap) : QMap where
  toFun N := A * Λ (B * N * Bᴴ) * Aᴴ
  map_add' N M := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c N := by simp [Matrix.mul_smul, Matrix.smul_mul]

theorem twist_apply (A B : QM) (Λ : QMap) (N : QM) : twist A B Λ N = A * Λ (B * N * Bᴴ) * Aᴴ := rfl

theorem twist_sub (A B : QM) (Λ Φ : QMap) : twist A B (Λ - Φ) = twist A B Λ - twist A B Φ := by
  ext N : 1; simp [twist_apply, Matrix.mul_sub, Matrix.sub_mul]

theorem twist_smul (A B : QM) (c : ℂ) (Λ : QMap) : twist A B (c • Λ) = c • twist A B Λ := by
  ext N : 1; simp [twist_apply, Matrix.mul_smul, Matrix.smul_mul]

theorem twist_cp (A B : QM) (Λ : QMap) (h : IsCompletelyPositive Λ) :
    IsCompletelyPositive (twist A B Λ) := by
  obtain ⟨K, hK⟩ := cp_kraus Λ h
  have : twist A B Λ = kraus (fun r => A * K r * B) := by
    ext N : 1
    rw [twist_apply, hK, kraus_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [this]; exact kraus_cp _

theorem twist_twist (A B A' B' : QM) (hA : A' * A = 1) (hB : B * B' = 1) (Λ : QMap) :
    twist A' B' (twist A B Λ) = Λ := by
  ext N : 1
  have hA2 : Aᴴ * A'ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hA, Matrix.conjTranspose_one]
  have hB2 : B'ᴴ * Bᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hB, Matrix.conjTranspose_one]
  have e : B * (B' * N * B'ᴴ) * Bᴴ = N := by
    calc B * (B' * N * B'ᴴ) * Bᴴ = (B * B') * N * (B'ᴴ * Bᴴ) := by simp [Matrix.mul_assoc]
      _ = N := by rw [hB, hB2]; simp
  rw [twist_apply, twist_apply, e]
  calc A' * (A * Λ N * Aᴴ) * A'ᴴ = (A' * A) * Λ N * (Aᴴ * A'ᴴ) := by simp [Matrix.mul_assoc]
    _ = Λ N := by rw [hA, hA2]; simp

theorem twist_mp (A B : QM) (T : QMap) (hT : IsMeasurePrepare T) : IsMeasurePrepare (twist A B T) := by
  obtain ⟨m, τ, F, hτ, hF, h⟩ := hT
  set G : Fin m → QM := fun x => Bᴴ * τ x * B with hG
  have hG0 : ∀ x, (G x).PosSemidef := fun x => (hτ x).1.conjTranspose_mul_mul_same B
  set c : Fin m → ℝ := fun x => ((G x).trace).re with hc
  have hc0 : ∀ x, 0 ≤ c x := fun x => (Complex.nonneg_iff.mp (hG0 x).trace_nonneg).1
  have hct : ∀ x, (G x).trace = ((c x : ℝ) : ℂ) := fun x => by
    have := (Complex.nonneg_iff.mp (hG0 x).trace_nonneg).2
    exact Complex.ext (by simp [hc]) (by simpa [hc] using this.symm)
  refine ⟨m, fun x => if c x = 0 then ((1 : ℂ) / 2) • (1 : QM) else (((1 / c x : ℝ)) : ℂ) • G x,
    fun x => ((c x : ℝ) : ℂ) • (A * F x * Aᴴ), ?_, ?_, ?_⟩
  · intro x
    by_cases h0 : c x = 0
    · simp only [h0, if_true]
      refine ⟨Matrix.PosSemidef.one.smul ?_, ?_⟩
      · rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
        exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)
      · simp [Matrix.trace_fin_two]
    · simp only [h0, if_false]
      refine ⟨(hG0 x).smul (by exact_mod_cast (by have := hc0 x; positivity : (0 : ℝ) ≤ 1 / c x)), ?_⟩
      rw [Matrix.trace_smul, hct]
      simp only [smul_eq_mul, ← Complex.ofReal_mul]
      rw [one_div, inv_mul_cancel₀ h0]; simp
  · intro x
    exact ((hF x).mul_mul_conjTranspose_same A).smul (by exact_mod_cast hc0 x)
  · intro N
    rw [twist_apply, h, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e1 : (τ x * (B * N * Bᴴ)).trace = ((G x) * N).trace := by
      calc (τ x * (B * N * Bᴴ)).trace = ((τ x * (B * N)) * Bᴴ).trace := by simp [Matrix.mul_assoc]
        _ = (Bᴴ * (τ x * (B * N))).trace := Matrix.trace_mul_comm _ _
        _ = ((G x) * N).trace := by simp [hG, Matrix.mul_assoc]
    rw [Matrix.mul_smul, Matrix.smul_mul, e1]
    by_cases h0 : c x = 0
    · have hG00 : G x = 0 := (hG0 x).trace_eq_zero_iff.mp (by rw [hct, h0]; simp)
      simp [h0, hG00]
    · simp only [h0, if_false]
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_smul]
      congr 1
      have h1 : ((1 / c x : ℝ) : ℂ) * ((c x : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, one_div_mul_cancel h0]; simp
      simp only [smul_eq_mul]
      linear_combination (-(G x * N).trace) * h1


theorem sep_twist (Λ : QMap) (A B A' B' : QM) (hA : A' * A = 1) (hB : B * B' = 1) (g : ℝ)
    (h : SepSandwich (twist A B Λ) g) : SepSandwich Λ g := by
  obtain ⟨T', hT, h1, h2⟩ := h
  refine ⟨twist A' B' T', twist_mp _ _ _ hT, ?_, ?_⟩
  · have : twist A' B' T' - Λ = twist A' B' (T' - twist A B Λ) := by
      rw [twist_sub, twist_twist A B A' B' hA hB]
    show IsCompletelyPositive (twist A' B' T' - Λ)
    rw [this]; exact twist_cp _ _ _ h1
  · have : ((g : ℝ) : ℂ) • Λ - twist A' B' T' = twist A' B' (((g : ℝ) : ℂ) • twist A B Λ - T') := by
      rw [twist_sub, twist_smul, twist_twist A B A' B' hA hB]
    show IsCompletelyPositive (((g : ℝ) : ℂ) • Λ - twist A' B' T')
    rw [this]; exact twist_cp _ _ _ h2


/-! ### The projective diameter bound -/

theorem rb {H : QM} (h : H.IsHermitian) (v : Qubit → ℂ) :
    (⨅ k, h.eigenvalues k) * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (H *ᵥ v)).re ∧
      (star v ⬝ᵥ (H *ᵥ v)).re ≤ (⨆ k, h.eigenvalues k) * (star v ⬝ᵥ v).re := by
  obtain ⟨U, hU1, hU2, hs⟩ := GuanQinQDP.Dev.Reach.spec H h
  set D : QM := Matrix.diagonal (fun i => ((h.eigenvalues i : ℝ) : ℂ)) with hD
  set w : Qubit → ℂ := Uᴴ *ᵥ v with hw
  have e1 : star v ⬝ᵥ (H *ᵥ v) = star w ⬝ᵥ (D *ᵥ w) := by
    rw [hs, hw, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have e2 : star w ⬝ᵥ w = star v ⬝ᵥ v := by
    rw [hw, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
  have e3 : (star v ⬝ᵥ (H *ᵥ v)).re = ∑ k, h.eigenvalues k * Complex.normSq (w k) := by
    rw [e1]
    simp [dotProduct, hD, Matrix.mulVec_diagonal, Complex.re_sum]
    simp only [Complex.normSq_apply, Fin.sum_univ_two]
    ring
  have e4 : ∑ k, Complex.normSq (w k) = (star v ⬝ᵥ v).re := by
    have := congrArg Complex.re e2
    simp [dotProduct, Complex.re_sum] at this ⊢
    simpa [Complex.normSq_apply, mul_comm] using this
  have hn : ∀ k, 0 ≤ Complex.normSq (w k) := fun k => Complex.normSq_nonneg _
  have hbdd1 : BddAbove (Set.range h.eigenvalues) := Set.finite_range _ |>.bddAbove
  have hbdd2 : BddBelow (Set.range h.eigenvalues) := Set.finite_range _ |>.bddBelow
  rw [e3]
  constructor
  · calc (⨅ k, h.eigenvalues k) * (star v ⬝ᵥ v).re
        = ∑ k, (⨅ k, h.eigenvalues k) * Complex.normSq (w k) := by rw [← Finset.mul_sum, e4]
      _ ≤ _ := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (ciInf_le hbdd2 k) (hn k)
  · calc _ ≤ ∑ k, (⨆ k, h.eigenvalues k) * Complex.normSq (w k) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (le_ciSup hbdd1 k) (hn k)
      _ = _ := by rw [← Finset.mul_sum, e4]

theorem diam_real (r m1 m2 nw x c c' : ℝ) (hr : 1 ≤ r) (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hc : 0 ≤ c) (hc' : 0 ≤ c') (hp : 0 ≤ nw + x) (hq : 0 ≤ nw - x)
    (h1 : nw + x ≤ r * m1 * c) (h2 : m2 * c ≤ nw - x)
    (h3 : nw + x ≤ r * m2 * c') (h4 : m1 * c' ≤ nw - x) :
    (r + 1) * x ≤ (r - 1) * nw := by
  have a1 : m2 * (nw + x) ≤ r * m1 * (nw - x) := by
    calc m2 * (nw + x) ≤ m2 * (r * m1 * c) := by gcongr
      _ = r * m1 * (m2 * c) := by ring
      _ ≤ r * m1 * (nw - x) := by gcongr
  have a2 : m1 * (nw + x) ≤ r * m2 * (nw - x) := by
    calc m1 * (nw + x) ≤ m1 * (r * m2 * c') := by gcongr
      _ = r * m2 * (m1 * c') := by ring
      _ ≤ r * m2 * (nw - x) := by gcongr
  have a3 : (m1 * m2) * (nw + x) ^ 2 ≤ (m1 * m2) * (r * (nw - x)) ^ 2 := by
    have := mul_le_mul a1 a2 (by positivity) (by positivity)
    nlinarith [this]
  have a4 : (nw + x) ^ 2 ≤ (r * (nw - x)) ^ 2 := le_of_mul_le_mul_left a3 (by positivity)
  have a5 : nw + x ≤ r * (nw - x) := by
    exact (pow_le_pow_iff_left₀ hp (by positivity) (by norm_num)).mp a4
  nlinarith [a5]


theorem hp_cp (Λ : QMap) (hcp : IsCompletelyPositive Λ) (N : QM) : (Λ N)ᴴ = Λ Nᴴ := by
  obtain ⟨K, hK⟩ := cp_kraus Λ hcp
  rw [hK, hK, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem eig_lower (Λ : QMap) (ε : ℝ) (hf : IsCompletelyPositive (Λ - (ε : ℂ) • repl)) (N : QM)
    (hN : N.PosSemidef) (hh : (Λ N).IsHermitian) : ε * N.trace.re ≤ ⨅ k, hh.eigenvalues k := by
  refine le_ciInf fun k => ?_
  have P := cp_pos' _ hf N hN
  have hu := eigvec_unit hh k
  set v := ⇑(hh.eigenvectorBasis k)
  have h0 := P.dotProduct_mulVec_nonneg v
  have e : (Λ - (ε : ℂ) • repl) N = Λ N - ((ε : ℂ) * N.trace) • (1 : QM) := by
    simp [repl_apply, smul_smul]
  rw [e, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hu] at h0
  rw [hh.eigenvalues_eq k]
  have := (Complex.nonneg_iff.mp h0).1
  simp only [Complex.sub_re, RCLike.re_to_complex, smul_eq_mul, mul_one] at this ⊢
  have hr : ((ε : ℂ) * N.trace).re = ε * N.trace.re := by simp
  rw [hr] at this
  linarith

theorem w_swap (θ : QM) (w : Qubit → ℂ) :
    star (![-(star (w 1)), star (w 0)] : Qubit → ℂ) ⬝ᵥ (θ *ᵥ ![-(star (w 1)), star (w 0)]) +
      star w ⬝ᵥ (θ *ᵥ w) = (star w ⬝ᵥ w) * θ.trace := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.trace_fin_two]
  ring

theorem w_swap_norm (w : Qubit → ℂ) :
    star (![-(star (w 1)), star (w 0)] : Qubit → ℂ) ⬝ᵥ ![-(star (w 1)), star (w 0)] = star w ⬝ᵥ w := by
  simp [dotProduct, Fin.sum_univ_two]
  ring

theorem quad_real (θ : QM) (hθ : θ.IsHermitian) (w : Qubit → ℂ) : (star w ⬝ᵥ (θ *ᵥ w)).im = 0 := by
  have h01 := congrFun (congrFun hθ 0) 1
  have h00 := congrFun (congrFun hθ 0) 0
  have h11 := congrFun (congrFun hθ 1) 1
  simp [Matrix.conjTranspose_apply] at h01 h00 h11
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have e0 : (θ 0 0).im = 0 := by
    have := congrArg Complex.im h00; simp at this; linarith
  have e1 : (θ 1 1).im = 0 := by
    have := congrArg Complex.im h11; simp at this; linarith
  have r1 := congrArg Complex.re h01
  have r2 := congrArg Complex.im h01
  simp at r1 r2
  have r2' : (θ 1 0).im = -(θ 0 1).im := by linarith
  rw [e0, e1, r1, r2']
  ring


theorem nrm_nonneg (z : Qubit → ℂ) : 0 ≤ (star z ⬝ᵥ z).re := by
  simp [dotProduct, Fin.sum_univ_two, Complex.mul_re]
  nlinarith [sq_nonneg (z 0).re, sq_nonneg (z 0).im, sq_nonneg (z 1).re, sq_nonneg (z 1).im]

theorem nrm_im (z : Qubit → ℂ) : (star z ⬝ᵥ z).im = 0 := by
  simp [dotProduct, Fin.sum_univ_two, Complex.mul_im]
  ring

theorem quad_cong (M A : QM) (w : Qubit → ℂ) :
    star (Aᴴ *ᵥ w) ⬝ᵥ (M *ᵥ (Aᴴ *ᵥ w)) = star w ⬝ᵥ ((A * M * Aᴴ) *ᵥ w) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  simp only [← Matrix.mulVec_mulVec]
  conv_rhs => rw [Matrix.dotProduct_mulVec]

theorem psd_pos_trace (M : QM) (hM : M.PosSemidef) (h : M ≠ 0) : 0 < M.trace.re := by
  have h0 := (Complex.nonneg_iff.mp hM.trace_nonneg)
  rcases h0.1.lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    apply h
    apply hM.trace_eq_zero_iff.mp
    exact Complex.ext (by simpa using h1.symm) (by simpa using h0.2.symm)

theorem diam (Λ : QMap) (hcp : IsCompletelyPositive Λ) (ε : ℝ) (hε : 0 < ε)
    (hf : IsCompletelyPositive (Λ - (ε : ℂ) • repl)) (r : ℝ) (hr : 1 ≤ r) (hrat : SpectralRatioLe Λ r)
    (A B B' : QM) (hB1 : B' * B = 1)
    (hu1 : A * Λ (B * Bᴴ) * Aᴴ = 1) (htp : ∀ N, (A * Λ (B * N * Bᴴ) * Aᴴ).trace = N.trace)
    (u : QM) (hh : uᴴ = u) (huu : u * u = 1) (ht : u.trace = 0) :
    (((r - 1) / (r + 1) : ℝ) • (1 : QM) - A * Λ (B * u * Bᴴ) * Aᴴ).PosSemidef ∧
    (((r - 1) / (r + 1) : ℝ) • (1 : QM) + A * Λ (B * u * Bᴴ) * Aᴴ).PosSemidef := by
  set θ : QM := A * Λ (B * u * Bᴴ) * Aᴴ with hθ
  have hθh : θ.IsHermitian := by
    show θᴴ = θ
    rw [hθ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hp_cp Λ hcp, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hh, Matrix.mul_assoc]
    simp [Matrix.mul_assoc]
  have hθt : θ.trace = 0 := by rw [hθ, htp, ht]
  have hP1 : (1 + u).PosSemidef := by
    have := (proj_psd u hh huu).smul (show (0 : ℂ) ≤ 2 by norm_num)
    convert this using 1
    rw [smul_smul]; norm_num
  have hP2 : (1 - u).PosSemidef := by
    have h' : (-u)ᴴ = -u := by rw [Matrix.conjTranspose_neg, hh]
    have h'' : (-u) * (-u) = 1 := by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, huu]
    have := (proj_psd (-u) h' h'').smul (show (0 : ℂ) ≤ 2 by norm_num)
    convert this using 1
    rw [smul_smul, sub_eq_add_neg]; norm_num
  have hne1 : B * (1 + u) * Bᴴ ≠ 0 := by
    intro h0
    have : (1 + u) = 0 := by
      calc (1 + u) = (B' * B) * (1 + u) * (Bᴴ * B'ᴴ) := by
            have : Bᴴ * B'ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hB1, Matrix.conjTranspose_one]
            rw [hB1, this]; simp
        _ = B' * (B * (1 + u) * Bᴴ) * B'ᴴ := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [h0]; simp
    have hu' : u = -1 := by
      have := congrArg (fun M => M - 1) this
      simpa using this
    rw [hu'] at ht
    simp [Matrix.trace_fin_two] at ht
  have hne2 : B * (1 - u) * Bᴴ ≠ 0 := by
    intro h0
    have : (1 - u) = 0 := by
      calc (1 - u) = (B' * B) * (1 - u) * (Bᴴ * B'ᴴ) := by
            have : Bᴴ * B'ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hB1, Matrix.conjTranspose_one]
            rw [hB1, this]; simp
        _ = B' * (B * (1 - u) * Bᴴ) * B'ᴴ := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [h0]; simp
    have hu' : u = 1 := by
      have := congrArg (fun M => 1 - M) this
      simpa using this.symm.symm
    rw [hu'] at ht
    simp [Matrix.trace_fin_two] at ht
  set Np := B * (1 + u) * Bᴴ with hNp
  set Nm := B * (1 - u) * Bᴴ with hNm
  have hNpP : Np.PosSemidef := hP1.mul_mul_conjTranspose_same B
  have hNmP : Nm.PosSemidef := hP2.mul_mul_conjTranspose_same B
  have hXpP : (Λ Np).PosSemidef := cp_pos' Λ hcp _ hNpP
  have hXmP : (Λ Nm).PosSemidef := cp_pos' Λ hcp _ hNmP
  have hXph := hXpP.isHermitian
  have hXmh := hXmP.isHermitian
  have eAp : A * Λ Np * Aᴴ = 1 + θ := by
    have : Np = B * Bᴴ + B * u * Bᴴ := by simp [hNp, Matrix.mul_add, Matrix.add_mul]
    rw [this, map_add, Matrix.mul_add, Matrix.add_mul, hu1]
  have eAm : A * Λ Nm * Aᴴ = 1 - θ := by
    have : Nm = B * Bᴴ - B * u * Bᴴ := by simp [hNm, Matrix.mul_sub, Matrix.sub_mul]
    rw [this, map_sub, Matrix.mul_sub, Matrix.sub_mul, hu1]
  have hm1p : 0 < ⨅ k, hXph.eigenvalues k :=
    lt_of_lt_of_le (mul_pos hε (psd_pos_trace _ hNpP hne1)) (eig_lower Λ ε hf Np hNpP hXph)
  have hm2p : 0 < ⨅ k, hXmh.eigenvalues k :=
    lt_of_lt_of_le (mul_pos hε (psd_pos_trace _ hNmP hne2)) (eig_lower Λ ε hf Nm hNmP hXmh)
  have hrp := hrat Np hNpP hXph
  have hrm := hrat Nm hNmP hXmh
  have qp : ∀ v : Qubit → ℂ, (star (Aᴴ *ᵥ v) ⬝ᵥ (Λ Np *ᵥ (Aᴴ *ᵥ v))).re =
      (star v ⬝ᵥ v).re + (star v ⬝ᵥ (θ *ᵥ v)).re := by
    intro v
    rw [quad_cong, eAp, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Complex.add_re]
  have qm : ∀ v : Qubit → ℂ, (star (Aᴴ *ᵥ v) ⬝ᵥ (Λ Nm *ᵥ (Aᴴ *ᵥ v))).re =
      (star v ⬝ᵥ v).re - (star v ⬝ᵥ (θ *ᵥ v)).re := by
    intro v
    rw [quad_cong, eAm, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
  have swap : ∀ w : Qubit → ℂ,
      (star (![-(star (w 1)), star (w 0)] : Qubit → ℂ) ⬝ᵥ (θ *ᵥ ![-(star (w 1)), star (w 0)])).re =
        -(star w ⬝ᵥ (θ *ᵥ w)).re ∧
      (star (![-(star (w 1)), star (w 0)] : Qubit → ℂ) ⬝ᵥ ![-(star (w 1)), star (w 0)]).re =
        (star w ⬝ᵥ w).re := by
    intro w
    refine ⟨?_, by rw [w_swap_norm]⟩
    have := w_swap θ w
    rw [hθt, mul_zero] at this
    have := congrArg Complex.re this
    simp only [Complex.add_re, Complex.zero_re] at this
    linarith
  have key0 : ∀ w : Qubit → ℂ, (star w ⬝ᵥ (θ *ᵥ w)).re ≤ (r - 1) / (r + 1) * (star w ⬝ᵥ w).re := by
    intro w
    obtain ⟨hx', hn'⟩ := swap w
    set w' : Qubit → ℂ := ![-(star (w 1)), star (w 0)] with hw'
    set nw := (star w ⬝ᵥ w).re
    set x := (star w ⬝ᵥ (θ *ᵥ w)).re
    have R1 := rb hXph (Aᴴ *ᵥ w)
    have R2 := rb hXmh (Aᴴ *ᵥ w)
    have R3 := rb hXph (Aᴴ *ᵥ w')
    have R4 := rb hXmh (Aᴴ *ᵥ w')
    have c0 := nrm_nonneg (Aᴴ *ᵥ w)
    have c1 := nrm_nonneg (Aᴴ *ᵥ w')
    have s1 := qp w
    have s2 := qm w
    have s3 := qp w'
    have s4 := qm w'
    rw [hx', hn'] at s3 s4
    have hp : 0 ≤ nw + x := by
      have := (Complex.nonneg_iff.mp (hXmP.dotProduct_mulVec_nonneg (Aᴴ *ᵥ w'))).1
      linarith
    have hq : 0 ≤ nw - x := by
      have := (Complex.nonneg_iff.mp (hXpP.dotProduct_mulVec_nonneg (Aᴴ *ᵥ w'))).1
      linarith
    have := diam_real r _ _ nw x _ _ hr hm1p hm2p c0 c1 hp hq
      (by calc nw + x = _ := s1.symm
            _ ≤ _ := R1.2
            _ ≤ _ := mul_le_mul_of_nonneg_right hrp c0)
      (by linarith [R2.1, s2])
      (by calc nw + x = _ := by linarith [s4]
            _ ≤ _ := R4.2
            _ ≤ _ := mul_le_mul_of_nonneg_right hrm c1)
      (by linarith [R3.1, s3])
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  have key : ∀ w : Qubit → ℂ, (star w ⬝ᵥ (θ *ᵥ w)).re ≤ (r - 1) / (r + 1) * (star w ⬝ᵥ w).re ∧
      -(star w ⬝ᵥ (θ *ᵥ w)).re ≤ (r - 1) / (r + 1) * (star w ⬝ᵥ w).re := by
    intro w
    refine ⟨key0 w, ?_⟩
    obtain ⟨hx', hn'⟩ := swap w
    have := key0 ![-(star (w 1)), star (w 0)]
    rw [hx', hn'] at this
    exact this
  have hs : (((r - 1) / (r + 1) : ℝ) • (1 : QM)) = (((r - 1) / (r + 1) : ℝ) : ℂ) • (1 : QM) := by
    ext i j; simp [Complex.real_smul]
  have hsh : ((((r - 1) / (r + 1) : ℝ) : ℂ) • (1 : QM)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp [Complex.star_def]
  rw [hs]
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsh.sub hθh, fun v => ?_⟩,
    Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsh.add hθh, fun v => ?_⟩⟩
  · rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
    refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · simp only [Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
      linarith [(key v).1]
    · simp only [Complex.sub_im, smul_eq_mul, Complex.im_ofReal_mul]
      rw [nrm_im, quad_real θ hθh v]; simp
  · rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
    refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · simp only [Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
      linarith [(key v).2]
    · simp only [Complex.add_im, smul_eq_mul, Complex.im_ofReal_mul]
      rw [nrm_im, quad_real θ hθh v]; simp


/-! ### Normal form: existence of the minimiser -/

noncomputable def fr (A : QM) : ℝ := ‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 + ‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2

theorem fr_trace (A : QM) : (A * Aᴴ).trace = ((fr A : ℝ) : ℂ) := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, fr,
    Matrix.diag_apply, Matrix.trace, Finset.sum_apply]
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  ring

theorem fr_det (A : QM) : 2 * ‖A.det‖ ≤ fr A := by
  rw [Matrix.det_fin_two, fr]
  have h1 := norm_sub_le (A 0 0 * A 1 1) (A 0 1 * A 1 0)
  rw [norm_mul, norm_mul] at h1
  nlinarith [sq_nonneg (‖A 0 0‖ - ‖A 1 1‖), sq_nonneg (‖A 0 1‖ - ‖A 1 0‖), norm_nonneg (A 0 0),
    norm_nonneg (A 1 1), norm_nonneg (A 0 1), norm_nonneg (A 1 0)]

theorem fr_entry (A : QM) (i j : Qubit) : ‖A i j‖ ≤ fr A + 1 := by
  have h : ‖A i j‖ ^ 2 ≤ fr A := by
    fin_cases i <;> fin_cases j <;> simp [fr] <;> nlinarith [sq_nonneg ‖A 0 0‖, sq_nonneg ‖A 0 1‖,
      sq_nonneg ‖A 1 0‖, sq_nonneg ‖A 1 1‖]
  nlinarith [norm_nonneg (A i j), sq_nonneg (‖A i j‖ - 1)]

/-- the objective `Tr(A Λ(B Bᴴ) Aᴴ)` -/
noncomputable def Fv (Λ : QMap) (A B : QM) : ℝ := (A * Λ (B * Bᴴ) * Aᴴ).trace.re

theorem Fv_ge (Λ : QMap) (ε : ℝ) (hf : IsCompletelyPositive (Λ - (ε : ℂ) • repl)) (A B : QM) :
    ε * fr A * fr B ≤ Fv Λ A B := by
  have P := cp_pos' _ hf (B * Bᴴ) (Matrix.posSemidef_self_mul_conjTranspose B)
  have P2 := (P.mul_mul_conjTranspose_same A).trace_nonneg
  have e : A * ((Λ - (ε : ℂ) • repl) (B * Bᴴ)) * Aᴴ =
      A * Λ (B * Bᴴ) * Aᴴ - (((ε : ℂ) * ((fr B : ℝ) : ℂ))) • (A * Aᴴ) := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, repl_apply, fr_trace, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_one]
  rw [e, Matrix.trace_sub, Matrix.trace_smul, fr_trace] at P2
  have := (Complex.nonneg_iff.mp P2).1
  simp only [Complex.sub_re, smul_eq_mul, Fv] at this ⊢
  have hr : (((ε : ℂ) * ((fr B : ℝ) : ℂ)) * ((fr A : ℝ) : ℂ)).re = ε * fr B * fr A := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hr] at this
  nlinarith

theorem cont_lin (Λ : QMap) : Continuous fun N : QM => Λ N := by
  refine continuous_matrix fun i j => ?_
  have : (fun N : QM => Λ N i j) = fun N => ∑ a, ∑ b, N a b * Λ (E a b) i j :=
    funext fun N => apply_eq Λ N i j
  rw [this]
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (show Continuous fun N : QM => N a b from
      (continuous_apply b).comp (continuous_apply a)).mul continuous_const

theorem cont_Fv (Λ : QMap) : Continuous fun p : QM × QM => Fv Λ p.1 p.2 := by
  unfold Fv
  refine Complex.continuous_re.comp (Continuous.matrix_trace ?_)
  refine (continuous_fst.matrix_mul ((cont_lin Λ).comp
    (continuous_snd.matrix_mul continuous_snd.matrix_conjTranspose))).matrix_mul
    continuous_fst.matrix_conjTranspose


/-! ### Normal form: first-order conditions -/

theorem refl_det (W : QM) (hW : W * W = 1) (ht : W.trace = 0) : W.det = -1 := by
  have h1 : W 0 0 + W 1 1 = 0 := by simpa [Matrix.trace_fin_two] using ht
  have h2 := congrFun (congrFun hW 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h2
  rw [Matrix.det_fin_two]
  have h3 : W 1 1 = -W 0 0 := by linear_combination h1
  rw [h3]
  linear_combination -h2

noncomputable def Gm (W : QM) (ε : ℝ) : QM :=
  (((Real.sqrt (1 - ε ^ 2))⁻¹ : ℝ) : ℂ) • ((1 : QM) + (ε : ℂ) • W)

theorem Gm_herm (W : QM) (hh : Wᴴ = W) (ε : ℝ) : (Gm W ε)ᴴ = Gm W ε := by
  unfold Gm
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hh]
  simp

theorem Gm_sq (W : QM) (hW : W * W = 1) (ε : ℝ) (he : |ε| < 1) :
    Gm W ε * Gm W ε = ((((1 - ε ^ 2)⁻¹ * (1 + ε ^ 2) : ℝ)) : ℂ) • (1 : QM)
      + ((((1 - ε ^ 2)⁻¹ * (2 * ε) : ℝ)) : ℂ) • W := by
  have hp : 0 < 1 - ε ^ 2 := by
    have := abs_lt.mp he; nlinarith
  have hs : (Real.sqrt (1 - ε ^ 2))⁻¹ * (Real.sqrt (1 - ε ^ 2))⁻¹ = (1 - ε ^ 2)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hp.le]
  unfold Gm
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, hs]
  have : ((1 : QM) + (ε : ℂ) • W) * ((1 : QM) + (ε : ℂ) • W)
      = (((1 + ε ^ 2 : ℝ)) : ℂ) • (1 : QM) + (((2 * ε : ℝ)) : ℂ) • W := by
    simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hW]
    push_cast
    module
  rw [this, smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]

theorem Gm_det (W : QM) (hW : W * W = 1) (ht : W.trace = 0) (ε : ℝ) (he : |ε| < 1) :
    ‖(Gm W ε).det‖ = 1 := by
  have hp : 0 < 1 - ε ^ 2 := by
    have := abs_lt.mp he; nlinarith
  have hd := refl_det W hW ht
  have h1 : W 0 0 + W 1 1 = 0 := by simpa [Matrix.trace_fin_two] using ht
  rw [Matrix.det_fin_two] at hd
  unfold Gm
  rw [Matrix.det_smul, Matrix.det_fin_two]
  have e : ((1 : QM) + (ε : ℂ) • W) 0 0 * ((1 : QM) + (ε : ℂ) • W) 1 1
      - ((1 : QM) + (ε : ℂ) • W) 0 1 * ((1 : QM) + (ε : ℂ) • W) 1 0 = (((1 - ε ^ 2 : ℝ)) : ℂ) := by
    simp
    push_cast
    linear_combination (ε : ℂ) * h1 + (ε : ℂ) ^ 2 * hd
  rw [e]
  simp only [Fintype.card_fin, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos hp, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hp)), inv_pow, Real.sq_sqrt hp.le]
  exact inv_mul_cancel₀ hp.ne'

theorem first_order (T τ : ℝ) (h : ∀ ε : ℝ, |ε| < 1 → 0 ≤ ε * τ + ε ^ 2 * T) : τ = 0 := by
  by_contra hτ
  have hκ : 0 < (2 * (|T| + 1) * (|τ| + 1))⁻¹ := by positivity
  set κ := (2 * (|T| + 1) * (|τ| + 1))⁻¹ with hκd
  have h1 : κ * (|τ| + 1) * (2 * (|T| + 1)) = 1 := by
    rw [hκd]; field_simp
  have hτ1 : κ * |τ| < 1 := by nlinarith [abs_nonneg T, abs_nonneg τ]
  have hT1 : κ * T < 1 := by
    have := le_abs_self T
    have h2 : 0 ≤ κ * (|T| + 1) * |τ| := by positivity
    have h3 : κ * T ≤ κ * |T| := mul_le_mul_of_nonneg_left this hκ.le
    nlinarith [abs_nonneg T, abs_nonneg τ]
  have := h (-κ * τ) (by rw [abs_mul, abs_neg, abs_of_pos hκ]; exact hτ1)
  have hτ2 : 0 < τ ^ 2 := by positivity
  nlinarith [mul_pos hκ hτ2]

theorem tr_real (M : QM) (hM : Mᴴ = M) : M.trace.im = 0 := by
  have := congrArg Matrix.trace hM
  rw [Matrix.trace_conjTranspose] at this
  have h2 := congrArg Complex.im this
  simp at h2
  linarith

theorem ineq_conv (T τ ε : ℝ) (hp : 0 < 1 - ε ^ 2)
    (h : T ≤ (1 - ε ^ 2)⁻¹ * (1 + ε ^ 2) * T + (1 - ε ^ 2)⁻¹ * (2 * ε) * τ) :
    0 ≤ ε * τ + ε ^ 2 * T := by
  have e : (1 - ε ^ 2) * ((1 - ε ^ 2)⁻¹ * (1 + ε ^ 2) * T + (1 - ε ^ 2)⁻¹ * (2 * ε) * τ)
      = (1 + ε ^ 2) * T + 2 * ε * τ := by field_simp
  have := mul_le_mul_of_nonneg_left h hp.le
  rw [e] at this
  nlinarith

theorem FvA (Λ : QMap) (A B W : QM) (hh : Wᴴ = W) (hW : W * W = 1) (ε : ℝ) (he : |ε| < 1) :
    Fv Λ (Gm W ε * A) B = ((1 - ε ^ 2)⁻¹ * (1 + ε ^ 2)) * (A * Λ (B * Bᴴ) * Aᴴ).trace.re
      + ((1 - ε ^ 2)⁻¹ * (2 * ε)) * ((A * Λ (B * Bᴴ) * Aᴴ) * W).trace.re := by
  unfold Fv
  rw [Matrix.conjTranspose_mul, Gm_herm W hh]
  have e1 : Gm W ε * A * Λ (B * Bᴴ) * (Aᴴ * Gm W ε)
      = Gm W ε * ((A * Λ (B * Bᴴ) * Aᴴ) * Gm W ε) := by simp only [Matrix.mul_assoc]
  rw [e1, Matrix.trace_mul_comm, Matrix.mul_assoc _ (Gm W ε) (Gm W ε), Gm_sq W hW ε he]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
    Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]

theorem FvB (Λ : QMap) (A B W : QM) (hh : Wᴴ = W) (hW : W * W = 1) (ε : ℝ) (he : |ε| < 1) :
    Fv Λ A (B * Gm W ε) = ((1 - ε ^ 2)⁻¹ * (1 + ε ^ 2)) * Fv Λ A B
      + ((1 - ε ^ 2)⁻¹ * (2 * ε)) * (A * Λ (B * W * Bᴴ) * Aᴴ).trace.re := by
  unfold Fv
  rw [Matrix.conjTranspose_mul, Gm_herm W hh]
  have e1 : B * Gm W ε * (Gm W ε * Bᴴ) = B * (Gm W ε * Gm W ε) * Bᴴ := by
    simp only [Matrix.mul_assoc]
  rw [e1, Gm_sq W hW ε he]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    map_add, map_smul, Matrix.trace_add, Matrix.trace_smul, Complex.add_re, smul_eq_mul,
    Complex.re_ofReal_mul]

theorem opt_cond (Λ : QMap) (A B : QM)
    (hmin : ∀ A' B' : QM, ‖A'.det‖ = 1 → ‖B'.det‖ = 1 → Fv Λ A B ≤ Fv Λ A' B')
    (hA : ‖A.det‖ = 1) (hB : ‖B.det‖ = 1) (W : QM) (hh : Wᴴ = W) (hW : W * W = 1)
    (ht : W.trace = 0) :
    ((A * Λ (B * Bᴴ) * Aᴴ) * W).trace.re = 0 ∧ (A * Λ (B * W * Bᴴ) * Aᴴ).trace.re = 0 := by
  have hFv : Fv Λ A B = (A * Λ (B * Bᴴ) * Aᴴ).trace.re := rfl
  constructor
  · refine first_order (Fv Λ A B) _ fun ε he => ?_
    have hp : 0 < 1 - ε ^ 2 := by have := abs_lt.mp he; nlinarith
    refine ineq_conv _ _ ε hp ?_
    have := hmin (Gm W ε * A) B (by rw [Matrix.det_mul, norm_mul, Gm_det W hW ht ε he, hA, one_mul]) hB
    rw [FvA Λ A B W hh hW ε he] at this
    exact this
  · refine first_order (Fv Λ A B) _ fun ε he => ?_
    have hp : 0 < 1 - ε ^ 2 := by have := abs_lt.mp he; nlinarith
    refine ineq_conv _ _ ε hp ?_
    have := hmin A (B * Gm W ε) hA (by rw [Matrix.det_mul, norm_mul, Gm_det W hW ht ε he, hB, mul_one])
    rw [FvB Λ A B W hh hW ε he] at this
    exact this

theorem exists_min (Λ : QMap) (hfr : FullRank Λ) :
    ∃ A B : QM, ‖A.det‖ = 1 ∧ ‖B.det‖ = 1 ∧
      ∀ A' B' : QM, ‖A'.det‖ = 1 → ‖B'.det‖ = 1 → Fv Λ A B ≤ Fv Λ A' B' := by
  obtain ⟨ε, hε, hf⟩ := hfr
  set R : ℝ := 2 + |Fv Λ 1 1| / ε with hR
  have hR2 : 2 ≤ R := by have : 0 ≤ |Fv Λ 1 1| / ε := by positivity
                         linarith
  have hR3 : Fv Λ 1 1 ≤ 2 * ε * R := by
    have : |Fv Λ 1 1| = ε * (|Fv Λ 1 1| / ε) := by field_simp
    nlinarith [le_abs_self (Fv Λ 1 1)]
  let S : Set (QM × QM) := {p | ‖p.1.det‖ = 1 ∧ ‖p.2.det‖ = 1}
  have hS : IsClosed S := by
    have h1 : Continuous fun p : QM × QM => ‖p.1.det‖ :=
      continuous_norm.comp ((Continuous.matrix_det continuous_id).comp continuous_fst)
    have h2 : Continuous fun p : QM × QM => ‖p.2.det‖ :=
      continuous_norm.comp ((Continuous.matrix_det continuous_id).comp continuous_snd)
    exact (isClosed_eq h1 continuous_const).inter (isClosed_eq h2 continuous_const)
  let Bx : Set QM := {A | ∀ i j, ‖A i j‖ ≤ R + 1}
  have hBx : IsCompact Bx := by
    have h0 : IsCompact (Set.pi Set.univ fun i : Qubit => Set.pi Set.univ fun j : Qubit =>
        Metric.closedBall (0 : ℂ) (R + 1)) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    have e : Bx = (Set.pi Set.univ fun i : Qubit => Set.pi Set.univ fun j : Qubit =>
        Metric.closedBall (0 : ℂ) (R + 1) : Set (Qubit → Qubit → ℂ)) := by
      ext A
      constructor
      · intro h
        refine Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j => ?_
        exact mem_closedBall_zero_iff.mpr (h i j)
      · intro h i j
        exact mem_closedBall_zero_iff.mp (Set.mem_univ_pi.mp (Set.mem_univ_pi.mp h i) j)
    rw [e]; exact h0
  let K : Set (QM × QM) := (Bx ×ˢ Bx) ∩ S
  have hK : IsCompact K := (hBx.prod hBx).inter_right hS
  have h11 : ((1 : QM), (1 : QM)) ∈ K := by
    have hb : (1 : QM) ∈ Bx := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp <;> linarith
    refine ⟨⟨hb, hb⟩, ?_, ?_⟩ <;> simp
  obtain ⟨p, hpK, hp⟩ := hK.exists_isMinOn ⟨_, h11⟩ (cont_Fv Λ).continuousOn
  refine ⟨p.1, p.2, hpK.2.1, hpK.2.2, fun A' B' hA' hB' => ?_⟩
  by_cases hin : (A', B') ∈ K
  · have h := isMinOn_iff.mp hp (A', B') hin
    exact h
  · have hp11 : Fv Λ p.1 p.2 ≤ Fv Λ 1 1 := by
      have h2 := isMinOn_iff.mp hp ((1 : QM), (1 : QM)) h11
      simpa using h2
    have hfrA := fr_det A'
    have hfrB := fr_det B'
    rw [hA'] at hfrA
    rw [hB'] at hfrB
    have hlow := Fv_ge Λ ε hf A' B'
    have hbig : R < fr A' ∨ R < fr B' := by
      by_contra hcon
      push Not at hcon
      apply hin
      refine ⟨⟨?_, ?_⟩, hA', hB'⟩
      · intro i j
        exact (fr_entry A' i j).trans (by linarith [hcon.1])
      · intro i j
        exact (fr_entry B' i j).trans (by linarith [hcon.2])
    have hfa : 0 ≤ fr A' := by unfold fr; positivity
    have hfb : 0 ≤ fr B' := by unfold fr; positivity
    refine hp11.trans ((hR3.trans ?_).trans hlow)
    rcases hbig with h | h
    · nlinarith [mul_nonneg (mul_nonneg hε.le (sub_nonneg.2 h.le)) hfb,
        mul_nonneg (mul_nonneg hε.le (by linarith : (0:ℝ) ≤ R)) (by linarith : (0:ℝ) ≤ fr B' - 2)]
    · nlinarith [mul_nonneg (mul_nonneg hε.le (sub_nonneg.2 h.le)) hfa,
        mul_nonneg (mul_nonneg hε.le (by linarith : (0:ℝ) ≤ R)) (by linarith : (0:ℝ) ≤ fr A' - 2)]

theorem tr_real2 (M N : QM) (hM : Mᴴ = M) (hN : Nᴴ = N) : (M * N).trace.im = 0 := by
  have h := congrArg Matrix.trace (Matrix.conjTranspose_mul M N)
  rw [Matrix.trace_conjTranspose, hM, hN, Matrix.trace_mul_comm N M] at h
  have h2 := congrArg Complex.im h
  simp at h2
  linarith

theorem dec_N (N : QM) : N = ((N.trace / 2 : ℂ)) • (1 : QM) + ((N 0 0 - N 1 1) / 2) • pa 3
    + ((N 0 1 + N 1 0) / 2) • pa 1 + (Complex.I * (N 0 1 - N 1 0) / 2) • pa 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pa, Matrix.trace_fin_two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

theorem normal_form (Λ : QMap) (hcp : IsCompletelyPositive Λ) (hfr : FullRank Λ) :
    ∃ A B A' B' : QM, A' * A = 1 ∧ A * A' = 1 ∧ B * B' = 1 ∧ B' * B = 1 ∧
      A * Λ (B * Bᴴ) * Aᴴ = 1 ∧ ∀ N, (A * Λ (B * N * Bᴴ) * Aᴴ).trace = N.trace := by
  obtain ⟨ε, hε, hf⟩ := hfr
  obtain ⟨A, B, hA, hB, hmin⟩ := exists_min Λ ⟨ε, hε, hf⟩
  set Y := A * Λ (B * Bᴴ) * Aᴴ with hY
  have hYp : Y.PosSemidef := by
    have := cp_pos' Λ hcp (B * Bᴴ) (Matrix.posSemidef_self_mul_conjTranspose B)
    exact this.mul_mul_conjTranspose_same A
  have hYh : Yᴴ = Y := hYp.isHermitian
  have hT : 0 < Y.trace.re := by
    have h1 := Fv_ge Λ ε hf A B
    have h2 := fr_det A
    have h3 := fr_det B
    rw [hA] at h2
    rw [hB] at h3
    have : Fv Λ A B = Y.trace.re := rfl
    nlinarith [mul_nonneg hε.le (sub_nonneg.2 h2), mul_nonneg hε.le (sub_nonneg.2 h3),
      mul_nonneg (mul_nonneg hε.le (sub_nonneg.2 h2)) (sub_nonneg.2 h3)]
  have hYtr : Y.trace = ((Y.trace.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp [tr_real Y hYh]
  -- optimality conditions for the three Pauli reflections
  have key : ∀ k : Fin 4, k ≠ 0 → (Y * pa k).trace = 0 ∧ (A * Λ (B * pa k * Bᴴ) * Aᴴ).trace = 0 := by
    intro k hk
    obtain ⟨h1, h2, h3⟩ := pa_props k hk
    obtain ⟨o1, o2⟩ := opt_cond Λ A B hmin hA hB (pa k) h1 h2 h3
    constructor
    · apply Complex.ext
      · exact o1
      · simpa using tr_real2 Y (pa k) hYh h1
    · apply Complex.ext
      · exact o2
      · have hZ : (B * pa k * Bᴴ)ᴴ = B * pa k * Bᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            h1, Matrix.mul_assoc]
        have hL : (Λ (B * pa k * Bᴴ))ᴴ = Λ (B * pa k * Bᴴ) := by rw [hp_cp Λ hcp, hZ]
        have : (A * Λ (B * pa k * Bᴴ) * Aᴴ)ᴴ = A * Λ (B * pa k * Bᴴ) * Aᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            hL]
          exact (Matrix.mul_assoc _ _ _).symm
        simpa using tr_real _ this
  have e1 := (key 1 (by decide)).1
  have e2 := (key 2 (by decide)).1
  have e3 := (key 3 (by decide)).1
  simp only [pa, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at e1 e2 e3
  simp at e1 e2 e3
  have h01 : Y 0 1 = 0 := by
    have : (Y 0 1 - Y 1 0) * Complex.I = 0 := by linear_combination e2
    have h := (mul_eq_zero.mp this).resolve_right Complex.I_ne_zero
    linear_combination (e1 + h) / 2
  have h10 : Y 1 0 = 0 := by linear_combination e1 - h01
  have h11 : Y 1 1 = Y 0 0 := by linear_combination -e3
  set c : ℝ := Y.trace.re / 2 with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  have hY00 : Y 0 0 = (c : ℂ) := by
    have h2 : Y.trace = Y 0 0 + Y 1 1 := by simp [Matrix.trace_fin_two]
    have h : Y 0 0 + Y 0 0 = ((Y.trace.re : ℝ) : ℂ) := by
      calc Y 0 0 + Y 0 0 = Y 0 0 + Y 1 1 := by rw [h11]
        _ = Y.trace := h2.symm
        _ = _ := hYtr
    rw [hc]; push_cast
    linear_combination h / 2
  have hYc : Y = (c : ℂ) • (1 : QM) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hY00, h01, h10, h11]
  have hφ : ∀ N : QM, (A * Λ (B * N * Bᴴ) * Aᴴ).trace = N.trace * (c : ℂ) := by
    intro N
    have k1 := (key 1 (by decide)).2
    have k2 := (key 2 (by decide)).2
    have k3 := (key 3 (by decide)).2
    conv_lhs => rw [dec_N N]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, map_add, map_smul,
      Matrix.trace_add, Matrix.trace_smul, k1, k2, k3, Matrix.mul_one, smul_eq_mul]
    have : (A * Λ (B * Bᴴ) * Aᴴ).trace = 2 * (c : ℂ) := by
      rw [← hY, hYtr, hc]; push_cast; ring
    rw [this]
    ring
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr (fun h => by simp [h] at hA)
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr (fun h => by simp [h] at hB)
  have hsq : 0 < Real.sqrt c := Real.sqrt_pos.mpr hcpos
  have hss : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hcpos.le
  have hs1 : (((Real.sqrt c : ℝ) : ℂ)) * (((Real.sqrt c)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hsq.ne']; simp
  have hs2 : (((Real.sqrt c)⁻¹ : ℝ) : ℂ) * (((Real.sqrt c)⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, hss, inv_mul_cancel₀ hcpos.ne']
    simp
  have hsh : ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • A)ᴴ = (((Real.sqrt c)⁻¹ : ℝ) : ℂ) • Aᴴ := by
    rw [Matrix.conjTranspose_smul]; simp
  refine ⟨(((Real.sqrt c)⁻¹ : ℝ) : ℂ) • A, B, (((Real.sqrt c : ℝ) : ℂ)) • A⁻¹, B⁻¹, ?_, ?_,
    Matrix.mul_nonsing_inv B hBu, Matrix.nonsing_inv_mul B hBu, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul A hAu, hs1, one_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv A hAu, mul_comm, hs1,
      one_smul]
  · have e : ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • A) * Λ (B * Bᴴ) * ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • A)ᴴ
        = ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) * (((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • (A * Λ (B * Bᴴ) * Aᴴ) := by
      rw [hsh]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [e, show A * Λ (B * Bᴴ) * Aᴴ = (c : ℂ) • (1 : QM) from hYc, smul_smul, hs2, one_smul]
  · intro N
    have e : ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • A) * Λ (B * N * Bᴴ) * ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • A)ᴴ
        = ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) * (((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • (A * Λ (B * N * Bᴴ) * Aᴴ) := by
      rw [hsh]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [e, Matrix.trace_smul, hφ N, smul_eq_mul]
    linear_combination N.trace * hs2

/-- Lemma 5.3, full-rank case: normal form + diameter bound + Bell-diagonal sandwich. -/
theorem fullrank_core (Λ : QMap) (hcp : IsCompletelyPositive Λ) (hu : Λ 1 = 1) (r : ℝ) (hr : 1 ≤ r)
    (hrat : SpectralRatioLe Λ r) (hfr : FullRank Λ) : SepSandwich Λ (gcost r) := by
  obtain ⟨ε, hε, hf⟩ := hfr
  obtain ⟨A, B, A', B', hA1, hA2, hB1, hB2, hu1, htp⟩ := normal_form Λ hcp ⟨ε, hε, hf⟩
  refine sep_twist Λ A B A' B' hA1 hB1 _ ?_
  have hr1 : 0 < r + 1 := by linarith
  have hs1 : (r - 1) / (r + 1) < 1 := by rw [div_lt_one hr1]; linarith
  have hg1 : 1 ≤ gcost r := le_max_left _ _
  have hg2 : 1 + 3 * ((r - 1) / (r + 1)) ≤ gcost r * (3 - 3 * ((r - 1) / (r + 1))) := by
    have h3 : 0 ≤ 3 - 3 * ((r - 1) / (r + 1)) := by linarith
    have h4 : (2 * r - 1) / 3 ≤ gcost r := le_max_right _ _
    have h5 := mul_le_mul_of_nonneg_right h4 h3
    have h6 : 1 + 3 * ((r - 1) / (r + 1)) = (2 * r - 1) / 3 * (3 - 3 * ((r - 1) / (r + 1))) := by
      field_simp; ring
    linarith
  refine sw_tp (twist A B Λ) (twist_cp A B Λ hcp) ?_ htp _ _ hs1 hg1 hg2 ?_
  · rw [twist_apply, Matrix.mul_one]; exact hu1
  · intro u hh huu ht
    exact diam Λ hcp ε hε hf r hr hrat A B B' hB2 hu1 htp u hh huu ht

theorem part1 : ∀ Λ : Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ, IsCompletelyPositive Λ → Λ 1 = 1 →
      ∀ r : ℝ, 1 ≤ r → SpectralRatioLe Λ r →
        ∃ T : Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ,
          IsMeasurePrepare T ∧ CPLe Λ T ∧ CPLe T (((gcost r : ℝ) : ℂ) • Λ) := by
  intro Λ hcp hu r hr hrat
  refine limit_core Λ hcp (gcost r) fun ν h0 h1 => ?_
  exact fullrank_core _ (mix_cp ν h0.le h1.le hcp) (mix_unital ν hu) r hr
    (mix_ratio ν h0.le h1.le hcp r hr hrat) (mix_fullRank ν h0 h1 hcp)

end GuanQinQDP.Dev.MeasPrep

namespace GuanQinQDP.Restricted.Supplement

theorem chk_measure_prepare_sandwich :
    (∀ Λ : Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ, IsCompletelyPositive Λ → Λ 1 = 1 →
      ∀ r : ℝ, 1 ≤ r → SpectralRatioLe Λ r →
        ∃ T : Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ,
          IsMeasurePrepare T ∧ CPLe Λ T ∧ CPLe T (((gcost r : ℝ) : ℂ) • Λ)) ∧
    (∀ r : ℝ, 1 ≤ r → ∀ t : ℝ, t < gcost r →
      ∃ Λ : Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ,
        IsCompletelyPositive Λ ∧ Λ 1 = 1 ∧ SpectralRatioLe Λ r ∧
          ¬ ∃ T : Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ,
            IsMeasurePrepare T ∧ CPLe Λ T ∧ CPLe T ((t : ℂ) • Λ)) :=
  ⟨GuanQinQDP.Dev.MeasPrep.part1, GuanQinQDP.Dev.MeasPrep.part2⟩

end GuanQinQDP.Restricted.Supplement
end

theorem solution : type_of% @GuanQinQDP.Restricted.Supplement.chk_measure_prepare_sandwich := @GuanQinQDP.Restricted.Supplement.chk_measure_prepare_sandwich
