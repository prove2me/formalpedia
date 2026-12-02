-- Prove2me | solution 1 for GuanQinQDP.Restricted.exact_sdp_characterization
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:38:34.63016+00:00
-- url     : https://prove2.me/submissions/371aa035-bb42-4602-acbd-c333f0a28e6d

import Definitions.hex_27.hex_66.Def_GuanQinQDP_Restricted_Model
import Theorems.hex_36.hex_7b.Thm_GuanQinQDP_Restricted_compression
import Theorems.hex_f9.hex_99.Thm_GuanQinQDP_Restricted_pure_member
import Theorems.hex_11.hex_b4.Thm_GuanQinQDP_Restricted_reachability_from_pure

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement

namespace GuanQinQDP.Dev.ExactSDP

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

/-- The feasible set of the equal-marginal program. -/
def Feas (R : Type) [Fintype R] : Set (Matrix (Qubit × R) (Qubit × R) ℂ × Matrix (Qubit × R) (Qubit × R) ℂ) :=
  {p | IsDensityMatrix p.1 ∧ IsDensityMatrix p.2 ∧ traceLeft p.1 = traceLeft p.2}

theorem tl_cont : Continuous (fun X : Matrix (Qubit × R) (Qubit × R) ℂ => traceLeft X) := by
  unfold traceLeft
  fun_prop

theorem feas_closed : IsClosed (Feas R) := by
  have : Feas R = ((Prod.fst ⁻¹' {ρ : Matrix (Qubit × R) (Qubit × R) ℂ | ρ.PosSemidef}) ∩
      (Prod.snd ⁻¹' {ρ : Matrix (Qubit × R) (Qubit × R) ℂ | ρ.PosSemidef})) ∩
      (({p | p.1.trace = 1} ∩ {p | p.2.trace = 1}) ∩ {p | traceLeft p.1 = traceLeft p.2}) := by
    ext p
    simp only [Feas, IsDensityMatrix, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]
    tauto
  rw [this]
  refine IsClosed.inter (IsClosed.inter (isClosed_psd.preimage continuous_fst)
    (isClosed_psd.preimage continuous_snd)) (IsClosed.inter (IsClosed.inter ?_ ?_) ?_)
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (tl_cont.comp continuous_fst) (tl_cont.comp continuous_snd)

theorem feas_compact : IsCompact (Feas R) := by
  classical
  have hbox : IsCompact ((Set.univ.pi fun a : Qubit × R => Set.univ.pi fun b : Qubit × R =>
      Metric.closedBall (0 : ℂ) 1) ×ˢ (Set.univ.pi fun a : Qubit × R => Set.univ.pi fun b : Qubit × R =>
      Metric.closedBall (0 : ℂ) 1)) :=
    IsCompact.prod (isCompact_univ_pi fun a => isCompact_univ_pi fun b => isCompact_closedBall _ _)
      (isCompact_univ_pi fun a => isCompact_univ_pi fun b => isCompact_closedBall _ _)
  refine hbox.of_isClosed_subset feas_closed ?_
  intro p hp
  refine ⟨fun a _ b _ => ?_, fun a _ b _ => ?_⟩
  · simpa using entry_le p.1 hp.1 a b
  · simpa using entry_le p.2 hp.2.1 a b

theorem feas_nonempty [Nonempty R] : (Feas R).Nonempty := by
  have hc : (0 : ℝ) < Fintype.card (Qubit × R) := by
    exact_mod_cast Fintype.card_pos
  have hP : ((1 : ℝ) / Fintype.card (Qubit × R)) • (1 : Matrix (Qubit × R) (Qubit × R) ℂ) |>.PosSemidef :=
    Matrix.PosSemidef.one.smul (by positivity)
  have hT : (((1 : ℝ) / Fintype.card (Qubit × R)) • (1 : Matrix (Qubit × R) (Qubit × R) ℂ)).trace = 1 := by
    rw [Matrix.trace_smul, Matrix.trace_one, Complex.real_smul]
    simp
    field_simp
  exact ⟨(_, _), ⟨hP, hT⟩, ⟨hP, hT⟩, rfl⟩

end Main

namespace Aux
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

theorem trace_mul_re_nonneg {n : Type} [Fintype n] [DecidableEq n] (M Y : Matrix n n ℂ)
    (hM : M.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (M * Y).trace.re := by
  obtain ⟨C, hC⟩ := factor Y hY
  have h1 : (M * Y).trace = (C * M * Cᴴ).trace := by
    rw [hC, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [h1]
  exact (Complex.nonneg_iff.mp (hM.mul_mul_conjTranspose_same C).trace_nonneg).1


section prof
variable {a : Type} [Fintype a] [DecidableEq a]
theorem E_psd {b : Type} [Fintype b] (E : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (hCP : IsCompletelyPositive E) (X : Matrix a a ℂ) (hX : X.PosSemidef) : (E X).PosSemidef := by
  have h := hCP 1 (X.submatrix Prod.snd Prod.snd) (hX.submatrix _)
  have h2 := h.submatrix (fun i => ((0 : Fin 1), i))
  convert h2 using 1
  ext i j
  rfl

theorem eff_prob_nonneg {n : Type} [Fintype n] [DecidableEq n] (M Y : Matrix n n ℂ)
    (hM : IsEffect M) (hY : Y.PosSemidef) : 0 ≤ effectProb M Y :=
  trace_mul_re_nonneg M Y hM.1 hY

theorem eff_prob_le_one {n : Type} [Fintype n] [DecidableEq n] (M Y : Matrix n n ℂ)
    (hM : IsEffect M) (hY : IsDensityMatrix Y) : effectProb M Y ≤ 1 := by
  have := trace_mul_re_nonneg (1 - M) Y hM.2 hY.1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hY.2] at this
  simp only [effectProb]
  simp at this
  linarith

end prof
end Aux


section New

theorem pullback_trace {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K]
    (A : Matrix ι ι ℂ →ₗ[ℂ] Matrix K K ℂ) (M : Matrix K K ℂ) (X : Matrix ι ι ℂ) :
    (M * A X).trace = (pullback A M * X).trace := by
  have hX : X = ∑ i, ∑ j, X i j • Matrix.single i j (1:ℂ) := by
    ext p q
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  have h1 : (M * A X).trace = ∑ i, ∑ j, X i j * (M * A (Matrix.single i j (1:ℂ))).trace := by
    conv_lhs => rw [hX]
    simp only [map_sum, map_smul, Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul]
  have h2 : (pullback A M * X).trace = ∑ a, ∑ b, pullback A M a b * X b a := by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [pullback, Matrix.of_apply]
  ring

theorem deficit_eq {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K]
    (A : Matrix ι ι ℂ →ₗ[ℂ] Matrix K K ℂ) (M : Matrix K K ℂ) (ρ σ : Matrix ι ι ℂ) (γ : ℝ) :
    deficit (⇑A) M ρ σ γ = pairValue (pullback (⇑A) M) ρ σ γ := by
  simp only [deficit, effectProb, pairValue, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub,
    Matrix.trace_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
  rw [pullback_trace A M ρ, pullback_trace A M σ]

theorem tl_applyFirst {I R : Type} [Fintype I] [Fintype R] (Φ : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    (hΦ : ∀ X, (Φ X).trace = X.trace) (X : Matrix (I × R) (I × R) ℂ) :
    traceLeft (applyFirst Φ X) = traceLeft X := by
  ext r r'
  have := hΦ (Matrix.of fun i i' => X (i, r) (i', r'))
  simpa [traceLeft, applyFirst, Matrix.trace] using this

theorem neighbor_tl {I R : Type} [Fintype I] [Fintype R] {ρ σ : Matrix (I × R) (I × R) ℂ}
    (h : NeighborFirst ρ σ) : traceLeft ρ = traceLeft σ := by
  obtain ⟨Φ, hΦ, h | h⟩ := h
  · rw [h, tl_applyFirst Φ hΦ.2]
  · rw [h, tl_applyFirst Φ hΦ.2]

theorem pv_le_one {C K : Type} [Fintype C] [DecidableEq C] [Fintype K] [DecidableEq K]
    (A : Matrix (Qubit × C) (Qubit × C) ℂ →ₗ[ℂ] Matrix K K ℂ)
    (hA : IsQuantumChannel A) (γ : ℝ) (hγ : 1 ≤ γ) (M : Matrix K K ℂ) (hM : IsEffect M)
    (ρ σ : Matrix (Qubit × C) (Qubit × C) ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    pairValue (pullback A M) ρ σ γ ≤ 1 := by
  rw [← deficit_eq]
  have hρ' : IsDensityMatrix (A ρ) := ⟨Aux.E_psd A hA.1 ρ hρ.1, by rw [hA.2, hρ.2]⟩
  have hσ' : IsDensityMatrix (A σ) := ⟨Aux.E_psd A hA.1 σ hσ.1, by rw [hA.2, hσ.2]⟩
  have h1 := Aux.eff_prob_le_one M _ hM hρ'
  have h2 := Aux.eff_prob_nonneg M _ hM hσ'.1
  simp only [deficit]
  nlinarith

theorem bdd_N {C K : Type} [Fintype C] [DecidableEq C] [Fintype K] [DecidableEq K]
    (A : Matrix (Qubit × C) (Qubit × C) ℂ →ₗ[ℂ] Matrix K K ℂ)
    (hA : IsQuantumChannel A) (γ : ℝ) (hγ : 1 ≤ γ) (M : Matrix K K ℂ) (hM : IsEffect M) :
    BddAbove {x | ∃ ρ σ : Matrix (Qubit × C) (Qubit × C) ℂ,
        IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ NeighborFirst ρ σ ∧
          x = pairValue (pullback A M) ρ σ γ} := by
  refine ⟨1, ?_⟩
  rintro x ⟨ρ, σ, hρ, hσ, -, rfl⟩
  exact pv_le_one A hA γ hγ M hM ρ σ hρ hσ


section Embed

variable {C : Type} [Fintype C] [DecidableEq C]

/-- `I ⊗ V`. -/
abbrev kr {s : ℕ} (V : Matrix C (Fin s) ℂ) : Matrix (Qubit × C) (Qubit × Fin s) ℂ :=
  Matrix.kronecker (1 : Matrix Qubit Qubit ℂ) V

theorem kr_conj_mul {s : ℕ} (V : Matrix C (Fin s) ℂ) (hV : Vᴴ * V = 1) :
    (kr V)ᴴ * kr V = 1 := by
  simp only [kr, Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hV,
    Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_kronecker_one]

theorem kr_mul_conj {s : ℕ} (V : Matrix C (Fin s) ℂ) :
    kr V * (kr V)ᴴ = Matrix.kronecker (1 : Matrix Qubit Qubit ℂ) (V * Vᴴ) := by
  simp only [kr, Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.mul_one]

theorem embed_density {s : ℕ} (V : Matrix C (Fin s) ℂ) (hV : Vᴴ * V = 1)
    {ρ' : Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ} (h : IsDensityMatrix ρ') :
    IsDensityMatrix (kr V * ρ' * (kr V)ᴴ) := by
  refine ⟨h.1.mul_mul_conjTranspose_same _, ?_⟩
  rw [Matrix.trace_mul_cycle, kr_conj_mul V hV, Matrix.one_mul, h.2]

theorem embed_supported {s : ℕ} (V : Matrix C (Fin s) ℂ) (hV : Vᴴ * V = 1)
    (ρ' : Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ) :
    SupportedOn V (kr V * ρ' * (kr V)ᴴ) := by
  unfold SupportedOn
  rw [← kr_mul_conj]
  have key := kr_conj_mul V hV
  calc kr V * (kr V)ᴴ * (kr V * ρ' * (kr V)ᴴ) * (kr V * (kr V)ᴴ)
      = kr V * ((kr V)ᴴ * kr V) * ρ' * ((kr V)ᴴ * kr V) * (kr V)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [key]; simp

theorem embed_pv {K : Type} [Fintype K] {s : ℕ}
    (A : Matrix (Qubit × C) (Qubit × C) ℂ → Matrix K K ℂ) (M : Matrix K K ℂ)
    (V : Matrix C (Fin s) ℂ) (ρ' σ' : Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ) (γ : ℝ) :
    pairValue (pullback A M) (kr V * ρ' * (kr V)ᴴ) (kr V * σ' * (kr V)ᴴ) γ =
      pairValue (compress A M V) ρ' σ' γ := by
  unfold pairValue compress
  have h1 : kr V * ρ' * (kr V)ᴴ - (γ : ℂ) • (kr V * σ' * (kr V)ᴴ) =
      kr V * (ρ' - (γ : ℂ) • σ') * (kr V)ᴴ := by
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [h1]
  congr 1
  calc (pullback A M * (kr V * (ρ' - (γ : ℂ) • σ') * (kr V)ᴴ)).trace
      = ((pullback A M * kr V * (ρ' - (γ : ℂ) • σ')) * (kr V)ᴴ).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((kr V)ᴴ * (pullback A M * kr V * (ρ' - (γ : ℂ) • σ'))).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

theorem applyFirst_kr {s : ℕ} (V : Matrix C (Fin s) ℂ)
    (Φ : Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ)
    (X : Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ) :
    applyFirst Φ (kr V * X * (kr V)ᴴ) = kr V * applyFirst Φ X * (kr V)ᴴ := by
  have hent : ∀ (Y : Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ) (a a' : Qubit) (c c' : C),
      (kr V * Y * (kr V)ᴴ) (a, c) (a', c') =
        ∑ j, ∑ j', V c j * Y (a, j) (a', j') * star (V c' j') := by
    intro Y a a' c c'
    simp [kr, Matrix.kronecker, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.conjTranspose_apply, Finset.sum_mul, mul_assoc, -Fin.sum_univ_two, apply_ite (starRingEnd ℂ), map_zero, mul_zero, mul_ite, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact Finset.sum_comm
  ext ⟨i, c⟩ ⟨i', c'⟩
  rw [hent]
  simp only [applyFirst, Matrix.of_apply]
  have h2 : (Matrix.of fun a a' : Qubit => (kr V * X * (kr V)ᴴ) (a, c) (a', c')) =
      ∑ j, ∑ j', (V c j * star (V c' j')) •
        (Matrix.of fun a a' : Qubit => X (a, j) (a', j')) := by
    ext a a'
    simp only [Matrix.of_apply, hent, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    ring
  rw [h2]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  ring

theorem embed_neighbor {s : ℕ} (V : Matrix C (Fin s) ℂ)
    {ρ σ : Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ} (h : NeighborFirst ρ σ) :
    NeighborFirst (kr V * ρ * (kr V)ᴴ) (kr V * σ * (kr V)ᴴ) := by
  obtain ⟨Φ, hΦ, h | h⟩ := h
  · exact ⟨Φ, hΦ, Or.inl (by rw [h, applyFirst_kr])⟩
  · exact ⟨Φ, hΦ, Or.inr (by rw [h, applyFirst_kr])⟩

theorem tl_proj {s : ℕ} (V : Matrix C (Fin s) ℂ)
    (X : Matrix (Qubit × C) (Qubit × C) ℂ) :
    traceLeft ((kr V)ᴴ * X * kr V) = Vᴴ * traceLeft X * V := by
  ext j j'
  simp [kr, Matrix.kronecker, traceLeft, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.sum_mul,
    Finset.mul_sum, -Fin.sum_univ_two, apply_ite (starRingEnd ℂ), map_zero, mul_zero, mul_ite, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Finset.sum_comm

end Embed

section Main2

theorem pv_herm {R : Type} [Fintype R] [DecidableEq R] (Bm ρ σ : Matrix R R ℂ)
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (γ : ℝ) :
    pairValue ((1/2 : ℂ) • (Bm + Bmᴴ)) ρ σ γ = pairValue Bm ρ σ γ := by
  unfold pairValue
  have hX : (ρ - (γ : ℂ) • σ)ᴴ = ρ - (γ : ℂ) • σ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hρ.eq, hσ.eq]
    simp
  have h1 : (Bmᴴ * (ρ - (γ : ℂ) • σ)).trace = star (Bm * (ρ - (γ : ℂ) • σ)).trace := by
    have : Bmᴴ * (ρ - (γ : ℂ) • σ) = ((ρ - (γ : ℂ) • σ) * Bm)ᴴ := by
      rw [Matrix.conjTranspose_mul, hX]
    rw [this, Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, h1]
  generalize (Bm * (ρ - (γ : ℂ) • σ)).trace = t
  simp [Complex.star_def]
  ring

theorem lval_attained {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (γ : ℝ) (hγ : 1 ≤ γ)
    (Bm : Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ) :
    ∃ ρ σ : Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ, IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧
      NeighborFirst ρ σ ∧ Lval γ Bm = pairValue Bm ρ σ γ ∧
      ∀ ρ' σ' : Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ, IsDensityMatrix ρ' → IsDensityMatrix σ' →
        traceLeft ρ' = traceLeft σ' → pairValue Bm ρ' σ' γ ≤ Lval γ Bm := by
  haveI : Nonempty (Fin s) := ⟨⟨0, hs1⟩⟩
  have hBh : ((1/2 : ℂ) • (Bm + Bmᴴ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm]
    simp
  obtain ⟨ρ, σ, hρ, hσ, htl, hpure, hmax⟩ :=
    pure_member (R := Fin s) (by simpa using hs2) γ hγ _ hBh
  have hmax' : ∀ ρ' σ' : Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ, IsDensityMatrix ρ' →
      IsDensityMatrix σ' → traceLeft ρ' = traceLeft σ' →
      pairValue Bm ρ' σ' γ ≤ pairValue Bm ρ σ γ := by
    intro ρ' σ' h1 h2 h3
    rw [← pv_herm Bm ρ' σ' h1.1.isHermitian h2.1.isHermitian,
      ← pv_herm Bm ρ σ hρ.1.isHermitian hσ.1.isHermitian]
    exact hmax ρ' σ' h1 h2 h3
  have hnb : NeighborFirst ρ σ := by
    rcases hpure with hp | hp
    · obtain ⟨Φ, hΦ, h⟩ := reachability_from_pure ρ σ hρ hσ hp htl
      exact ⟨Φ, hΦ, Or.inl h⟩
    · obtain ⟨Φ, hΦ, h⟩ := reachability_from_pure σ ρ hσ hρ hp htl.symm
      exact ⟨Φ, hΦ, Or.inr h⟩
  have hbdd : BddAbove {x | ∃ ρ σ : Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ,
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ traceLeft ρ = traceLeft σ ∧
        x = pairValue Bm ρ σ γ} := by
    refine ⟨pairValue Bm ρ σ γ, ?_⟩
    rintro x ⟨ρ', σ', h1, h2, h3, rfl⟩
    exact hmax' ρ' σ' h1 h2 h3
  have hmem : pairValue Bm ρ σ γ ∈ {x | ∃ ρ σ : Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ,
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ traceLeft ρ = traceLeft σ ∧
        x = pairValue Bm ρ σ γ} := ⟨ρ, σ, hρ, hσ, htl, rfl⟩
  have hL : Lval γ Bm = pairValue Bm ρ σ γ := by
    refine le_antisymm (csSup_le ⟨_, hmem⟩ ?_) (le_csSup hbdd hmem)
    rintro x ⟨ρ', σ', h1, h2, h3, rfl⟩
    exact hmax' ρ' σ' h1 h2 h3
  refine ⟨ρ, σ, hρ, hσ, hnb, hL, ?_⟩
  intro ρ' σ' h1 h2 h3
  exact le_csSup hbdd ⟨ρ', σ', h1, h2, h3, rfl⟩

theorem iso_one {C : Type} [Fintype C] [DecidableEq C] (c0 : C) :
    ∃ V : Matrix C (Fin 1) ℂ, Vᴴ * V = 1 :=
  ⟨Matrix.of fun c _ => if c = c0 then 1 else 0, by
    ext j j'
    fin_cases j
    fin_cases j'
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]⟩

end Main2

section Main3

variable {C K : Type} [Fintype C] [DecidableEq C] [Fintype K] [DecidableEq K]

theorem supported_eq {s : ℕ} (V : Matrix C (Fin s) ℂ)
    {ρ : Matrix (Qubit × C) (Qubit × C) ℂ} (h : SupportedOn V ρ) :
    ρ = kr V * ((kr V)ᴴ * ρ * kr V) * (kr V)ᴴ := by
  unfold SupportedOn at h
  rw [← kr_mul_conj] at h
  calc ρ = (kr V * (kr V)ᴴ) * ρ * (kr V * (kr V)ᴴ) := h.symm
    _ = _ := by simp only [Matrix.mul_assoc]

theorem proj_density {s : ℕ} (V : Matrix C (Fin s) ℂ) (hV : Vᴴ * V = 1)
    {ρ : Matrix (Qubit × C) (Qubit × C) ℂ} (hρ : IsDensityMatrix ρ) (h : SupportedOn V ρ) :
    1 ≤ s ∧ IsDensityMatrix ((kr V)ᴴ * ρ * kr V) := by
  have htr : ((kr V)ᴴ * ρ * kr V).trace = 1 := by
    have e := supported_eq V h
    have : ρ.trace = ((kr V)ᴴ * ρ * kr V).trace := by
      conv_lhs => rw [e]
      rw [Matrix.trace_mul_cycle, kr_conj_mul V hV, Matrix.one_mul]
    rw [← this, hρ.2]
  refine ⟨?_, hρ.1.conjTranspose_mul_mul_same _, htr⟩
  by_contra hs
  have hs0 : s = 0 := by omega
  subst hs0
  have : ((kr V)ᴴ * ρ * kr V).trace = 0 := by
    simp [Matrix.trace]
  rw [htr] at this
  exact one_ne_zero this

theorem compressedValue_eq
    (A : Matrix (Qubit × C) (Qubit × C) ℂ →ₗ[ℂ] Matrix K K ℂ) [Nonempty C]
    (hA : IsQuantumChannel A) (γ : ℝ) (hγ : 1 ≤ γ) (M : Matrix K K ℂ) (hM : IsEffect M) :
    compressedValue (⇑A) M γ = sSup {x | ∃ ρ σ : Matrix (Qubit × C) (Qubit × C) ℂ,
        IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ NeighborFirst ρ σ ∧
          x = pairValue (pullback (⇑A) M) ρ σ γ} := by
  have hcomp := compression A hA γ hγ M hM
  have hbN := bdd_N A hA γ hγ M hM
  set N' : Set ℝ := {x | ∃ ρ σ : Matrix (Qubit × C) (Qubit × C) ℂ,
        IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ NeighborFirst ρ σ ∧
          (∃ s : ℕ, s ≤ 2 ∧ ∃ V : Matrix C (Fin s) ℂ, Vᴴ * V = 1 ∧
            SupportedOn V ρ ∧ SupportedOn V σ) ∧
          x = pairValue (pullback (⇑A) M) ρ σ γ} with hN'
  have hbN' : BddAbove N' := by
    refine hbN.mono ?_
    rintro x ⟨ρ, σ, h1, h2, h3, -, h5⟩
    exact ⟨ρ, σ, h1, h2, h3, h5⟩
  set W : Set ℝ := {x | ∃ s : ℕ, 1 ≤ s ∧ s ≤ 2 ∧ ∃ V : Matrix C (Fin s) ℂ, Vᴴ * V = 1 ∧
    x = Lval γ (compress (⇑A) M V)} with hW
  have hWsub : ∀ w ∈ W, w ∈ N' := by
    rintro w ⟨s, hs1, hs2, V, hV, rfl⟩
    obtain ⟨ρ, σ, hρ, hσ, hn, hL, -⟩ := lval_attained hs1 hs2 γ hγ (compress (⇑A) M V)
    refine ⟨kr V * ρ * (kr V)ᴴ, kr V * σ * (kr V)ᴴ, embed_density V hV hρ, embed_density V hV hσ,
      embed_neighbor V hn, ⟨s, hs2, V, hV, embed_supported V hV _, embed_supported V hV _⟩, ?_⟩
    rw [embed_pv, hL]
  obtain ⟨c0⟩ := (inferInstance : Nonempty C)
  obtain ⟨V1, hV1⟩ := iso_one c0
  have hWne : W.Nonempty := ⟨_, 1, le_refl _, by norm_num, V1, hV1, rfl⟩
  have hbW : BddAbove W := hbN'.mono fun w hw => hWsub w hw
  have hN'W : ∀ x ∈ N', x ≤ sSup W := by
    rintro x ⟨ρ, σ, hρ, hσ, hn, ⟨s, hs2, V, hV, hSρ, hSσ⟩, rfl⟩
    obtain ⟨hs1, hρ'⟩ := proj_density V hV hρ hSρ
    obtain ⟨-, hσ'⟩ := proj_density V hV hσ hSσ
    have hρe := supported_eq V hSρ
    have hσe := supported_eq V hSσ
    have hle := (lval_attained hs1 hs2 γ hγ (compress (⇑A) M V)).choose_spec.choose_spec.2.2.2.2
      _ _ hρ' hσ' (by
        rw [tl_proj, tl_proj, neighbor_tl hn])
    refine le_trans ?_ (le_csSup hbW ⟨s, hs1, hs2, V, hV, rfl⟩)
    refine le_trans (le_of_eq ?_) hle
    rw [← embed_pv, ← hρe, ← hσe]
  have hN'ne : N'.Nonempty := ⟨_, hWsub _ hWne.some_mem⟩
  have hS : sSup W = sSup N' :=
    le_antisymm (csSup_le hWne fun w hw => le_csSup hbN' (hWsub w hw)) (csSup_le hN'ne hN'W)
  calc compressedValue (⇑A) M γ = sSup W := rfl
    _ = sSup N' := hS
    _ = _ := hcomp.symm

end Main3

section Main4

variable {C K : Type} [Fintype C] [DecidableEq C] [Fintype K] [DecidableEq K]

theorem iso_compact (s : ℕ) : IsCompact {V : Matrix C (Fin s) ℂ | Vᴴ * V = 1} := by
  have hbox : IsCompact (Set.univ.pi fun c : C => Set.univ.pi fun j : Fin s =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun c => isCompact_univ_pi fun j => isCompact_closedBall _ _
  refine hbox.of_isClosed_subset (isClosed_eq (by fun_prop) continuous_const) ?_
  suffices hh : ∀ V : Matrix C (Fin s) ℂ, Vᴴ * V = 1 → ∀ c j, ‖V c j‖ ≤ 1 by
    intro V hV c _ j _
    exact mem_closedBall_zero_iff.mpr (hh V hV c j)
  intro V hV c j
  have h := congrFun (congrFun hV j) j
  have e : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re]
  have h1 : ∑ c, ‖V c j‖ ^ 2 = 1 := by
    rw [Matrix.mul_apply] at h
    have := congrArg Complex.re h
    simpa only [Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.re_sum, e,
      Complex.one_re] using this
  have h2 : ‖V c j‖ ^ 2 ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (f := fun c => ‖V c j‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ c)
  nlinarith [norm_nonneg (V c j)]

theorem kr_cont (s : ℕ) : Continuous (fun V : Matrix C (Fin s) ℂ => kr V) := by
  refine continuous_pi fun p => continuous_pi fun q => ?_
  simp only [kr, Matrix.kronecker, Matrix.kroneckerMap_apply]
  fun_prop

theorem Lval_eq {s : ℕ} (γ : ℝ) (Bm : Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ) :
    Lval γ Bm = sSup ((fun p : Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ ×
      Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ => pairValue Bm p.1 p.2 γ) '' Feas (Fin s)) := by
  unfold Lval
  congr 1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_image, Feas, Prod.exists]
  constructor
  · rintro ⟨ρ, σ, h1, h2, h3, rfl⟩
    exact ⟨ρ, σ, ⟨h1, h2, h3⟩, rfl⟩
  · rintro ⟨ρ, σ, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨ρ, σ, h1, h2, h3, rfl⟩

theorem G_cont (A : Matrix (Qubit × C) (Qubit × C) ℂ → Matrix K K ℂ) (M : Matrix K K ℂ)
    (γ : ℝ) (s : ℕ) :
    Continuous (fun V : Matrix C (Fin s) ℂ => Lval γ (compress A M V)) := by
  have hk : Continuous (fun q : Matrix C (Fin s) ℂ ×
      (Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ × Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ) =>
      kr q.1) := (kr_cont s).comp continuous_fst
  have hf : Continuous (Function.uncurry fun (V : Matrix C (Fin s) ℂ)
      (p : Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ × Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ) =>
      pairValue (compress A M V) p.1 p.2 γ) := by
    unfold pairValue compress Function.uncurry
    fun_prop
  have := IsCompact.continuous_sSup (f := fun (V : Matrix C (Fin s) ℂ)
      (p : Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ × Matrix (Qubit × Fin s) (Qubit × Fin s) ℂ) =>
      pairValue (compress A M V) p.1 p.2 γ) (feas_compact (R := Fin s)) hf
  convert this using 1
  funext V
  exact Lval_eq γ _

theorem attain_s (A : Matrix (Qubit × C) (Qubit × C) ℂ → Matrix K K ℂ) (M : Matrix K K ℂ)
    (γ : ℝ) (s : ℕ) (hne : ∃ V : Matrix C (Fin s) ℂ, Vᴴ * V = 1) :
    ∃ V0 : Matrix C (Fin s) ℂ, V0ᴴ * V0 = 1 ∧ ∀ V : Matrix C (Fin s) ℂ, Vᴴ * V = 1 →
      Lval γ (compress A M V) ≤ Lval γ (compress A M V0) := by
  obtain ⟨V0, h0, hmax⟩ := (iso_compact (C := C) s).exists_isMaxOn hne (G_cont A M γ s).continuousOn
  exact ⟨V0, h0, fun V hV => isMaxOn_iff.mp hmax V hV⟩

theorem part_one [Nonempty C] (A : Matrix (Qubit × C) (Qubit × C) ℂ → Matrix K K ℂ)
    (M : Matrix K K ℂ) (γ : ℝ) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ 2 ∧ ∃ V : Matrix C (Fin s) ℂ, Vᴴ * V = 1 ∧
      ∀ s' : ℕ, 1 ≤ s' → s' ≤ 2 → ∀ V' : Matrix C (Fin s') ℂ, V'ᴴ * V' = 1 →
        Lval γ (compress A M V') ≤ Lval γ (compress A M V) := by
  obtain ⟨c0⟩ := (inferInstance : Nonempty C)
  obtain ⟨V1, h1, hm1⟩ := attain_s A M γ 1 (iso_one c0)
  by_cases h2 : ∃ V : Matrix C (Fin 2) ℂ, Vᴴ * V = 1
  · obtain ⟨V2, h2', hm2⟩ := attain_s A M γ 2 h2
    rcases le_total (Lval γ (compress A M V1)) (Lval γ (compress A M V2)) with hle | hle
    · refine ⟨2, by norm_num, le_refl _, V2, h2', ?_⟩
      intro s' hs1 hs2 V' hV'
      rcases (by omega : s' = 1 ∨ s' = 2) with rfl | rfl
      · exact (hm1 V' hV').trans hle
      · exact hm2 V' hV'
    · refine ⟨1, le_refl _, by norm_num, V1, h1, ?_⟩
      intro s' hs1 hs2 V' hV'
      rcases (by omega : s' = 1 ∨ s' = 2) with rfl | rfl
      · exact hm1 V' hV'
      · exact (hm2 V' hV').trans hle
  · refine ⟨1, le_refl _, by norm_num, V1, h1, ?_⟩
    intro s' hs1 hs2 V' hV'
    rcases (by omega : s' = 1 ∨ s' = 2) with rfl | rfl
    · exact hm1 V' hV'
    · exact absurd ⟨V', hV'⟩ h2

end Main4

end New

end GuanQinQDP.Dev.ExactSDP

open scoped Matrix

namespace GuanQinQDP.Restricted

open GuanQinQDP.Dev.ExactSDP

theorem chk_exact_sdp_characterization {C K : Type} [Fintype C] [DecidableEq C] [Nonempty C]
    [Fintype K] [DecidableEq K] (A : Matrix (Qubit × C) (Qubit × C) ℂ →ₗ[ℂ] Matrix K K ℂ)
    (hA : IsQuantumChannel A) (γ : ℝ) (hγ : 1 ≤ γ) (E : Set (Matrix K K ℂ))
    (hE : ∀ M ∈ E, IsEffect M) :
    (∀ M ∈ E, ∃ s : ℕ, 1 ≤ s ∧ s ≤ 2 ∧ ∃ V : Matrix C (Fin s) ℂ, Vᴴ * V = 1 ∧
      ∀ s' : ℕ, 1 ≤ s' → s' ≤ 2 → ∀ V' : Matrix C (Fin s') ℂ, V'ᴴ * V' = 1 →
        Lval γ (compress A M V') ≤ Lval γ (compress A M V)) ∧
    profileFirst E A γ = sSup ((fun M => compressedValue A M γ) '' E) := by
  refine ⟨fun M _ => part_one A M γ, ?_⟩
  by_cases hEe : E = ∅
  · subst hEe
    simp [profileFirst]
  obtain ⟨M0, hM0⟩ := Set.nonempty_iff_ne_empty.mpr hEe
  obtain ⟨P0, hP0⟩ := feas_nonempty (R := C)
  have hF : ∀ M ∈ E, compressedValue (⇑A) M γ = sSup {x | ∃ ρ σ : Matrix (Qubit × C) (Qubit × C) ℂ,
        IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ NeighborFirst ρ σ ∧
          x = pairValue (pullback (⇑A) M) ρ σ γ} :=
    fun M hM => compressedValue_eq A hA γ hγ M (hE M hM)
  have hNne : ∀ M : Matrix K K ℂ, {x | ∃ ρ σ : Matrix (Qubit × C) (Qubit × C) ℂ,
        IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ NeighborFirst ρ σ ∧
          x = pairValue (pullback (⇑A) M) ρ σ γ}.Nonempty := fun M =>
    ⟨_, P0.1, P0.1, hP0.1, hP0.1, neighborFirst_refl _, rfl⟩
  unfold profileFirst
  set S := {x | ∃ ρ σ : Matrix (Qubit × C) (Qubit × C) ℂ, ∃ M ∈ E,
    IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ NeighborFirst ρ σ ∧ x = deficit (⇑A) M ρ σ γ} with hS
  have hSbdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro x ⟨ρ, σ, M, hM, h1, h2, h3, rfl⟩
    rw [deficit_eq]
    exact pv_le_one A hA γ hγ M (hE M hM) ρ σ h1 h2
  have hFbdd : BddAbove ((fun M => compressedValue (⇑A) M γ) '' E) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨M, hM, rfl⟩
    show compressedValue (⇑A) M γ ≤ 1
    rw [hF M hM]
    refine csSup_le (hNne M) ?_
    rintro x ⟨ρ, σ, h1, h2, h3, rfl⟩
    exact pv_le_one A hA γ hγ M (hE M hM) ρ σ h1 h2
  refine le_antisymm (csSup_le ⟨_, P0.1, P0.1, M0, hM0, hP0.1, hP0.1, neighborFirst_refl _, rfl⟩ ?_)
    (csSup_le ⟨_, M0, hM0, rfl⟩ ?_)
  · rintro x ⟨ρ, σ, M, hM, h1, h2, h3, rfl⟩
    rw [deficit_eq]
    calc _ ≤ sSup {x | ∃ ρ σ : Matrix (Qubit × C) (Qubit × C) ℂ,
          IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ NeighborFirst ρ σ ∧
            x = pairValue (pullback (⇑A) M) ρ σ γ} :=
          le_csSup (bdd_N A hA γ hγ M (hE M hM)) ⟨ρ, σ, h1, h2, h3, rfl⟩
      _ = compressedValue (⇑A) M γ := (hF M hM).symm
      _ ≤ _ := le_csSup hFbdd ⟨M, hM, rfl⟩
  · rintro _ ⟨M, hM, rfl⟩
    show compressedValue (⇑A) M γ ≤ _
    rw [hF M hM]
    refine csSup_le (hNne M) ?_
    rintro x ⟨ρ, σ, h1, h2, h3, rfl⟩
    rw [← deficit_eq]
    exact le_csSup hSbdd ⟨ρ, σ, M, hM, h1, h2, h3, rfl⟩

end GuanQinQDP.Restricted
end

theorem solution : type_of% @GuanQinQDP.Restricted.chk_exact_sdp_characterization := @GuanQinQDP.Restricted.chk_exact_sdp_characterization
