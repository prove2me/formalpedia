-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P99.similar_channels_d_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T00:42:37.967206+00:00
-- url     : https://prove2.me/submissions/60f3ec94-6935-4916-befd-a9bafb48a873

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_d7.hex_72.Def_QAlgorithms_Defs_QuantumInformation
import Definitions.hex_34.hex_f7.Def_QAlgorithms_Papers_Independent_Dependency50_P48
import Definitions.hex_64.hex_d8.Def_QAlgorithms_Papers_Independent_Information100_P69
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_64.hex_d5.Def_FuchsVdGraaf_qBhattacharyya
import Theorems.hex_1d.hex_49.Thm_DiamondNorm_le_diamond_of_cp_sub
import Theorems.hex_61.hex_ac.Thm_MayersQBC_uhlmann_purification
import Theorems.hex_23.hex_b4.Thm_FuchsThesis_Fidelity_eq_3_28
import Theorems.hex_8b.hex_7e.Thm_FuchsVdGraaf_theorem_1

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P69 (diamond CP)
open QAlgorithms.Papers.Independent.Dependency50.P48 (IsDilation receiver)
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder NNReal Matrix.Norms.L2Operator

noncomputable section

namespace D1

/-! ### Scalar bookkeeping -/

theorem star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have h2 : ‖z‖ ^ 2 = Complex.normSq z := by
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
  rw [h2, Complex.normSq_apply]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-! ### The two square-root functional calculi -/

variable {B : Type} [Fintype B] [DecidableEq B]

theorem sqrt_posSemidef (X : Matrix B B ℂ) : (CFC.sqrt X).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)

theorem cfc_sqrt_eq (X : Matrix B B ℂ) (hX : X.PosSemidef) :
    cfc Real.sqrt X = CFC.sqrt X := by
  have h : (0 : Matrix B B ℂ) ≤ X := hX.nonneg
  have e : cfc Real.sqrt X
      = cfc (fun x : ℝ => ((NNReal.sqrt x.toNNReal : ℝ≥0) : ℝ)) X := by
    refine cfc_congr ?_
    intro x hx
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg h hx
    simp only []
    rw [Real.coe_sqrt, Real.coe_toNNReal x hx0]
  rw [e, ← cfc_nnreal_eq_real NNReal.sqrt X h, ← CFC.sqrt_eq_cfc]

theorem traceNorm_bridge (M : Matrix B B ℂ) :
    WildeQIT.traceNorm M = QAlgorithms.traceNorm M := by
  rw [WildeQIT.traceNorm, QAlgorithms.traceNorm,
    cfc_sqrt_eq _ (Matrix.posSemidef_conjTranspose_mul_self M)]

theorem inner_posSemidef (r0 r1 : Matrix B B ℂ) (h0 : r0.PosSemidef) :
    (CFC.sqrt r1 * r0 * CFC.sqrt r1).PosSemidef := by
  have hs := sqrt_posSemidef r1
  have := h0.conjTranspose_mul_mul_same (CFC.sqrt r1)
  rwa [hs.isHermitian] at this

theorem fidelity_bridge (r0 r1 : Matrix B B ℂ) (h0 : r0.PosSemidef) (h1 : r1.PosSemidef) :
    (Matrix.trace (CFC.sqrt (CFC.sqrt r1 * r0 * CFC.sqrt r1))).re = rootFidelity r1 r0 := by
  rw [rootFidelity, cfc_sqrt_eq r1 h1, cfc_sqrt_eq _ (inner_posSemidef r0 r1 h0)]

/-- Fuchs-van de Graaf in `QAlgorithms` vocabulary. -/
theorem two_sub_two_rootFidelity_le_traceNorm
    (r0 r1 : Matrix B B ℂ) (h0 : IsDensityMatrix r0) (h1 : IsDensityMatrix r1) :
    2 - 2 * rootFidelity r1 r0 ≤ QAlgorithms.traceNorm (r0 - r1) := by
  have hd0 : WildeQIT.IsDensityOperator r0 := ⟨h0.1, h0.2⟩
  have hd1 : WildeQIT.IsDensityOperator r1 := ⟨h1.1, h1.2⟩
  have hmain := (FuchsVdGraaf.theorem_1 r0 r1 hd0 hd1).2.2.2.1.1
  rw [(FuchsThesis.Fidelity.eq_3_28 r0 r1 hd0 hd1).1,
    fidelity_bridge r0 r1 h0.1 h1.1, traceNorm_bridge] at hmain
  linarith

theorem traceNorm_neg (M : Matrix B B ℂ) :
    QAlgorithms.traceNorm (-M) = QAlgorithms.traceNorm M := by
  rw [QAlgorithms.traceNorm, QAlgorithms.traceNorm, Matrix.conjTranspose_neg, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg]

/-! ### The canonical purification -/

def pur (sigma : Matrix B B ℂ) : EuclideanSpace ℂ (B × B) :=
  WithLp.toLp 2 fun p => (cfc Real.sqrt sigma) p.2 p.1

theorem traceLeft_pur (sigma : Matrix B B ℂ) (h : sigma.PosSemidef) :
    traceLeft (pureDensity (pur sigma)) = sigma := by
  have hsq : CFC.sqrt sigma * CFC.sqrt sigma = sigma :=
    CFC.sqrt_mul_sqrt_self sigma h.nonneg
  have hherm : (CFC.sqrt sigma)ᴴ = CFC.sqrt sigma := (sqrt_posSemidef sigma).isHermitian
  ext b b'
  simp only [traceLeft, pureDensity, pur, Matrix.of_apply, cfc_sqrt_eq sigma h]
  have step : ∀ a : B, conj (CFC.sqrt sigma b' a) = CFC.sqrt sigma a b' := by
    intro a
    calc conj (CFC.sqrt sigma b' a) = (CFC.sqrt sigma)ᴴ a b' := rfl
      _ = CFC.sqrt sigma a b' := by rw [hherm]
  calc ∑ a, CFC.sqrt sigma b a * conj (CFC.sqrt sigma b' a)
      = ∑ a, CFC.sqrt sigma b a * CFC.sqrt sigma a b' := by
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [step a]
    _ = (CFC.sqrt sigma * CFC.sqrt sigma) b b' := rfl
    _ = sigma b b' := by rw [hsq]

theorem isState_pur (sigma : Matrix B B ℂ) (h : IsDensityMatrix sigma) :
    IsState (pur sigma) := by
  have hm := traceLeft_pur sigma h.1
  have key : (∑ p : B × B, ‖(pur sigma) p‖ ^ 2) = 1 := by
    have hre : ∀ p : B × B, ‖(pur sigma) p‖ ^ 2
        = ((pur sigma) p * conj ((pur sigma) p)).re := by
      intro p
      rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
      simp [Complex.normSq_apply, Complex.mul_re]
    simp only [hre]
    rw [← Complex.re_sum]
    have hsum : (∑ p : B × B, (pur sigma) p * conj ((pur sigma) p)) = sigma.trace := by
      rw [Matrix.trace]
      have hb : ∀ b : B, sigma.diag b
          = ∑ a : B, (pur sigma) (a, b) * conj ((pur sigma) (a, b)) := by
        intro b
        have := congrFun (congrFun hm b) b
        simp only [traceLeft, pureDensity, Matrix.of_apply] at this
        exact this.symm
      simp only [hb]
      rw [Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [hsum, h.2]
    simp
  have hsq : ‖pur sigma‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    exact key
  have hroot : ‖pur sigma‖ = Real.sqrt (‖pur sigma‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg _)).symm
  rw [show IsState (pur sigma) = (‖pur sigma‖ = 1) from rfl, hroot, hsq, Real.sqrt_one]

/-! ### Channels -/

theorem isDensityMatrix_apply {iota kappa : Type} [Fintype iota] [DecidableEq iota]
    [Fintype kappa] (Phi : Superop iota kappa) (hPhi : IsChannel Phi)
    (rho : Matrix iota iota ℂ) (hrho : IsDensityMatrix rho) :
    IsDensityMatrix (Phi rho) := by
  obtain ⟨m, K, hk, hrep⟩ := hPhi
  rw [hrep rho, krausApply]
  constructor
  · refine Matrix.posSemidef_sum _ ?_
    intro j _
    have := hrho.1.conjTranspose_mul_mul_same (K j)ᴴ
    rwa [Matrix.conjTranspose_conjTranspose] at this
  · have hterm : ∀ j, (K j * rho * (K j)ᴴ).trace = ((K j)ᴴ * K j * rho).trace :=
      fun j => Matrix.trace_mul_cycle (K j) rho ((K j)ᴴ)
    rw [Matrix.trace_sum]
    simp only [hterm]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, hk, Matrix.one_mul, hrho.2]

theorem cp_of_isChannel {iota kappa : Type} [Fintype iota] [Fintype kappa] [DecidableEq iota]
    {Phi : Superop iota kappa} (h : IsChannel Phi) : CP Phi := by
  obtain ⟨m, K, _, hrep⟩ := h
  exact ⟨m, K, hrep⟩

theorem idTensorSuperop_sub {R iota kappa : Type} (Phi Psi : Superop iota kappa)
    (X : Matrix (R × iota) (R × iota) ℂ) :
    idTensorSuperop (R := R) (Phi - Psi) X
      = idTensorSuperop (R := R) Phi X - idTensorSuperop (R := R) Psi X := by
  ext p q
  simp [idTensorSuperop]

variable {t : ℕ}

/-- A superoperator out of a one-dimensional input is multiplication by a fixed matrix. -/
theorem scalar_of_isChannel (E : Superop (Fin 1) (Fin t)) (hE : IsChannel E)
    (rho : Matrix (Fin 1) (Fin 1) ℂ) : E rho = (rho 0 0) • E 1 := by
  obtain ⟨m, F, _, hrep⟩ := hE
  ext q q'
  rw [hrep rho, hrep 1]
  simp only [krausApply, Matrix.sum_apply, Matrix.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_one, Matrix.one_apply_eq, smul_eq_mul]
  ring

/-! ### Index translation -/

def gq (t : ℕ) : Fin t ≃ Fin 1 × Fin t := (Equiv.uniqueProd (Fin t) (Fin 1)).symm

def ge (t : ℕ) : Fin (1 * t) ≃ Fin 1 × Fin t := (finCongr (Nat.one_mul t)).trans (gq t)

def pe (t : ℕ) : Fin t × Fin (1 * t) ≃ (Fin 1 × Fin t) × (Fin 1 × Fin t) :=
  (Equiv.prodCongr (gq t) (ge t)).trans (Equiv.prodComm _ _)

theorem pe_apply (x : Fin t × Fin (1 * t)) : pe t x = (ge t x.2, gq t x.1) := rfl

theorem gq_apply (q : Fin t) : gq t q = (0, q) := rfl

/-- The output state, carried on the index type the diamond norm produces. -/
def sig (E : Superop (Fin 1) (Fin t)) : Matrix (Fin 1 × Fin t) (Fin 1 × Fin t) ℂ :=
  Matrix.of fun p q => E 1 p.2 q.2

theorem sig_submatrix (E : Superop (Fin 1) (Fin t)) :
    sig E = (E 1).submatrix (gq t).symm (gq t).symm := rfl

theorem isDensityMatrix_sig (E : Superop (Fin 1) (Fin t)) (hE : IsChannel E) :
    IsDensityMatrix (sig E) := by
  have hone : IsDensityMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    refine ⟨Matrix.PosSemidef.one, ?_⟩
    rw [Matrix.trace_one]; simp
  have hE1 := isDensityMatrix_apply E hE 1 hone
  constructor
  · rw [sig_submatrix]
    exact (Matrix.posSemidef_submatrix_equiv (gq t).symm).mpr hE1.1
  · have htr : (sig E).trace = (E 1).trace := by
      simp only [Matrix.trace, Matrix.diag, sig, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      simp
    rw [htr]
    exact hE1.2

/-! ### Reading a unit vector as a dilation -/

def mkU (psi : EuclideanSpace ℂ ((Fin 1 × Fin t) × (Fin 1 × Fin t))) :
    Matrix (Fin t × Fin (1 * t)) (Fin 1) ℂ :=
  Matrix.of fun x _ => psi (pe t x)

theorem mkU_apply (psi : EuclideanSpace ℂ ((Fin 1 × Fin t) × (Fin 1 × Fin t)))
    (x : Fin t × Fin (1 * t)) (c : Fin 1) : mkU psi x c = psi (pe t x) := rfl

theorem isDilation_mkU (psi : EuclideanSpace ℂ ((Fin 1 × Fin t) × (Fin 1 × Fin t)))
    (h : IsState psi) : IsDilation (mkU (t := t) psi) := by
  have hn : (∑ y, ‖psi y‖ ^ 2) = 1 := by
    have h1 : ‖psi‖ ^ 2 = 1 := by rw [show ‖psi‖ = 1 from h]; norm_num
    rwa [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at h1
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi; subst hj
  rw [Matrix.mul_apply, Matrix.one_apply_eq]
  have hstep : ∀ x : Fin t × Fin (1 * t),
      (mkU (t := t) psi)ᴴ 0 x * mkU (t := t) psi x 0
        = ((‖psi (pe t x)‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Matrix.conjTranspose_apply]
    exact star_mul_self_eq _
  simp only [hstep]
  rw [← Complex.ofReal_sum, Equiv.sum_comp (pe t) (fun y => ‖psi y‖ ^ 2), hn]
  norm_num

theorem receiver_mkU (psi : EuclideanSpace ℂ ((Fin 1 × Fin t) × (Fin 1 × Fin t)))
    (rho : Matrix (Fin 1) (Fin 1) ℂ) (q q' : Fin t) :
    receiver (mkU (t := t) psi) rho q q'
      = rho 0 0 * traceLeft (pureDensity psi) (gq t q) (gq t q') := by
  simp only [receiver, traceRight, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, mkU_apply, Fin.sum_univ_one, traceLeft, pureDensity]
  rw [Finset.mul_sum,
    ← Equiv.sum_comp (ge t)
      (fun a => rho 0 0 * (psi (a, gq t q) * conj (psi (a, gq t q'))))]
  refine Finset.sum_congr rfl ?_
  intro e _
  simp only [pe_apply]
  rw [show ∀ z : ℂ, (starRingEnd ℂ) z = star z from fun _ => rfl]
  ring

/-! ### The spectral norm of a single column -/

theorem specNorm_eq_norm {m : Type} [Fintype m] (A : Matrix m (Fin 1) ℂ) :
    specNorm A = ‖A‖ := rfl

theorem specNorm_col_sq {m : Type} [Fintype m] (A : Matrix m (Fin 1) ℂ) :
    specNorm A ^ 2 = ∑ x : m, ‖A x 0‖ ^ 2 := by
  have hd : Aᴴ * A = Matrix.diagonal (fun _ : Fin 1 => ((∑ x : m, ‖A x 0‖ ^ 2 : ℝ) : ℂ)) := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi; subst hj
    rw [Matrix.mul_apply, Matrix.diagonal_apply_eq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [Matrix.conjTranspose_apply, Complex.ofReal_pow, star_mul_self_eq]
    push_cast
    ring
  have h1 : ‖A‖ * ‖A‖ = ‖Aᴴ * A‖ := (Matrix.l2_opNorm_conjTranspose_mul_self A).symm
  rw [specNorm_eq_norm, sq, h1, hd, Matrix.l2_opNorm_diagonal, pi_norm_const,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-! ### The diamond hypothesis, instantiated -/

theorem traceNorm_one_fin1 :
    QAlgorithms.traceNorm (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) ≤ 1 := by
  have hps : (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ).PosSemidef := Matrix.PosSemidef.one
  have hb : cfc Real.sqrt (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) = 1 := by
    rw [cfc_sqrt_eq _ hps, CFC.sqrt_one]
  rw [QAlgorithms.traceNorm, Matrix.conjTranspose_one, Matrix.one_mul, hb, Matrix.trace_one]
  simp

theorem traceNorm_sig_sub_lt
    (E0 E1 : Superop (Fin 1) (Fin t)) (h0 : IsChannel E0) (h1 : IsChannel E1)
    (epsilon : ℝ) (hclose : diamond (E0 - E1) < epsilon) :
    QAlgorithms.traceNorm (sig E0 - sig E1) < epsilon := by
  have hle := DiamondNorm.le_diamond_of_cp_sub (A := Fin 1) (B := Fin t) E0 E1
    (cp_of_isChannel h0) (cp_of_isChannel h1)
    (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) traceNorm_one_fin1
  have hid : idTensorSuperop (R := Fin 1) (E0 - E1)
      (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) = sig E0 - sig E1 := by
    ext p q
    rw [idTensorSuperop_sub]
    simp only [Matrix.sub_apply, sig, Matrix.of_apply, idTensorSuperop]
    congr 2 <;> · ext i i'
                  have hx : ((1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)
                      (p.1, i) (q.1, i')) = 1 := by
                    rw [Matrix.one_apply]; simp [Subsingleton.elim (p.1, i) (q.1, i')]
                  rw [Matrix.of_apply, hx, Matrix.one_apply]
                  simp [Subsingleton.elim i i']
  rw [hid] at hle
  linarith

/-! ### Uhlmann's norm identity -/

theorem norm_sub_sq_of_states {I : Type} [Fintype I] (psi phi : EuclideanSpace ℂ I)
    (hp : IsState psi) (hq : IsState phi) (F : ℝ)
    (hF : inner ℂ psi phi = ((F : ℝ) : ℂ)) :
    ‖psi - phi‖ ^ 2 = 2 - 2 * F := by
  have h := @norm_sub_sq ℂ (EuclideanSpace ℂ I) _ _ _ psi phi
  rw [hF] at h
  rw [show RCLike.re ((F : ℝ) : ℂ) = F from rfl] at h
  rw [h, show ‖psi‖ = 1 from hp, show ‖phi‖ = 1 from hq]
  ring

end D1

open D1

theorem solution
    (t : ℕ) (ht : 0 < t)
    (E0 E1 : Superop (Fin 1) (Fin t))
    (hE0 : IsChannel E0) (hE1 : IsChannel E1)
    (epsilon : ℝ) (hclose : diamond (E0 - E1) < epsilon) :
    ∃ U0 U1 : Matrix (Fin t × Fin (1 * t)) (Fin 1) ℂ,
      IsDilation U0 ∧ receiver U0 = E0 ∧
      IsDilation U1 ∧ receiver U1 = E1 ∧
      specNorm (U0 - U1) ^ 2 < (1 : ℝ) * epsilon := by
  -- the two output states, on the index type the diamond norm hands us
  have hs0 : IsDensityMatrix (sig E0) := isDensityMatrix_sig E0 hE0
  have hs1 : IsDensityMatrix (sig E1) := isDensityMatrix_sig E1 hE1
  -- their canonical purifications
  have hp0 : IsState (pur (sig E0)) := isState_pur _ hs0
  have hp1 : IsState (pur (sig E1)) := isState_pur _ hs1
  have hm0 : traceLeft (pureDensity (pur (sig E0))) = sig E0 := traceLeft_pur _ hs0.1
  have hm1 : traceLeft (pureDensity (pur (sig E1))) = sig E1 := traceLeft_pur _ hs1.1
  -- Uhlmann: a purification of `sig E0` with maximal overlap
  obtain ⟨psi01, hst01, hmar01, hinner⟩ :=
    MayersQBC.uhlmann_purification (pur (sig E0)) (pur (sig E1)) hp0 hp1
  rw [hm0, hm1] at hinner
  rw [hm0] at hmar01
  refine ⟨mkU psi01, mkU (pur (sig E1)), isDilation_mkU _ hst01, ?_,
    isDilation_mkU _ hp1, ?_, ?_⟩
  · funext rho
    ext q q'
    rw [receiver_mkU, hmar01, scalar_of_isChannel E0 hE0 rho]
    simp [sig, gq_apply]
  · funext rho
    ext q q'
    rw [receiver_mkU, hm1, scalar_of_isChannel E1 hE1 rho]
    simp [sig, gq_apply]
  · -- the spectral norm of the difference is the distance between the two vectors
    have hcol : specNorm (mkU psi01 - mkU (pur (sig E1))) ^ 2
        = ‖psi01 - pur (sig E1)‖ ^ 2 := by
      rw [specNorm_col_sq, EuclideanSpace.norm_eq,
        Real.sq_sqrt (by positivity)]
      rw [← Equiv.sum_comp (pe t) (fun y => ‖(psi01 - pur (sig E1)) y‖ ^ 2)]
      refine Finset.sum_congr rfl ?_
      intro x _
      simp [mkU_apply]
    rw [hcol, norm_sub_sq_of_states _ _ hst01 hp1 _ hinner]
    -- Fuchs-van de Graaf closes the gap
    have hfv := two_sub_two_rootFidelity_le_traceNorm (sig E1) (sig E0) hs1 hs0
    have hneg : QAlgorithms.traceNorm (sig E1 - sig E0)
        = QAlgorithms.traceNorm (sig E0 - sig E1) := by
      rw [← traceNorm_neg (sig E0 - sig E1)]
      congr 1
      abel
    rw [hneg] at hfv
    have hdia := traceNorm_sig_sub_lt E0 E1 hE0 hE1 epsilon hclose
    linarith

end
