-- Prove2me | solution 1 for HKOT23.GKKT.pls_pure_reconstruction_exists
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:10:45.497247+00:00
-- url     : https://prove2.me/submissions/8ed7aaed-e984-4367-88a0-2306880b8fd8

import Definitions.hex_a4.hex_09.Def_HKOT23Verified_Def_HKOT23_ProjectedLS
import Definitions.hex_e2.hex_d0.Def_HKOT23Verified_HKOT23ProjectedLS
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_9a.hex_29.Thm_HKOT23_GKKT_density_leading_eigenvalue_exists
import Theorems.hex_88.hex_7b.Thm_HKOT23_GKKT_normalized_leading_projector_trace_error
import Theorems.hex_34.hex_a7.Thm_HKOT23_GKKT_overlap_of_pure_trace_error
import Theorems.hex_7b.hex_54.Thm_HKOT23_GKKT_pls_threshold_exists
import Theorems.hex_0d.hex_0b.Thm_HKOT23_GKKT_projectedLS_threshold_bound
import Theorems.hex_23.hex_1d.Thm_HKOT23_GKKT_pure_sub_positive_eigenvalue_unique
import Theorems.hex_89.hex_34.Thm_HKOT23_GKKT_traceNorm_le_two_operatorNorm_of_positive_unique
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT

theorem pureDensity_trace {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) (hz : ‖z‖=1) :
    Matrix.trace (Matrix.vecMulVec z.ofLp (star z.ofLp))=1 := by
  rw [Matrix.trace_vecMulVec]
  change inner ℂ z z=1
  rw [inner_self_eq_norm_sq_to_K,hz]
  norm_num











end HKOT23.GKKT

end
section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.TraceMoments

theorem trace_power_eigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (q : ℕ) :
    (Matrix.trace (A^q)).re=∑ i, (hA.eigenvalues i)^q := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [← map_pow]
  simp only [Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  simp [Matrix.diagonal_pow, Matrix.trace, Function.comp_def, ← Complex.ofReal_pow]









end HKOT23.TraceMoments

end
section
set_option autoImplicit false
open scoped ComplexOrder
open scoped Matrix.Norms.L2Operator

namespace HKOT23.GKKT

theorem projectedLS_trace {d : ℕ} (L : Matrix (Fin d) (Fin d) ℂ)
    (hL : L.IsHermitian) (threshold : ℝ) :
    Matrix.trace (projectedLS L hL threshold) =
      ((∑ i, max 0 (hL.eigenvalues i-threshold) : ℝ) : ℂ) := by
  unfold projectedLS
  simp only [Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,Matrix.one_mul]
  simp [Matrix.trace_diagonal]



theorem projectedLS_is_state_of_threshold {d : ℕ} (L : Matrix (Fin d) (Fin d) ℂ)
    (hL : L.IsHermitian) (threshold : ℝ)
    (hroot : ∑ i, max 0 (hL.eigenvalues i-threshold)=1) :
    (projectedLS L hL threshold).PosSemidef ∧ Matrix.trace (projectedLS L hL threshold)=1 := by
  refine ⟨projectedLS_posSemidef L hL threshold,?_⟩
  rw [projectedLS_trace,hroot]
  norm_num

/-- A trace-one Hermitian least-squares estimate produces a density matrix
by the exact threshold formula used in the reference. -/
theorem projectedLS_state_exists {d : ℕ} (L : Matrix (Fin d) (Fin d) ℂ)
    (hL : L.IsHermitian) (htrace : Matrix.trace L=1) :
    ∃ threshold : ℝ, 0 ≤ threshold ∧
      (∑ i, max 0 (hL.eigenvalues i-threshold)=1) ∧
      (projectedLS L hL threshold).PosSemidef ∧
      Matrix.trace (projectedLS L hL threshold)=1 := by
  have hs : (∑ i, hL.eigenvalues i)=1 := by
    simpa only [pow_one,htrace,Complex.one_re] using
      (HKOT23.TraceMoments.trace_power_eigenvalues L hL 1).symm
  obtain ⟨x,hx,hroot⟩ := pls_threshold_exists hL.eigenvalues hs
  exact ⟨x,hx,hroot,projectedLS_is_state_of_threshold L hL x hroot⟩

theorem entry_norm_le_operatorNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin d) : ‖A i j‖ ≤ ‖A‖ := by
  let v := EuclideanSpace.single j (1:ℂ)
  let T := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) A
  have he : (T v).ofLp i=A i j := by
    simp [T,v,Matrix.ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct,PiLp.single_apply]
  calc
    _ = ‖(T v).ofLp i‖ := congrArg norm he.symm
    _ ≤ ‖T v‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖T‖*‖v‖ := T.le_opNorm v
    _ = ‖A‖ := by simp [T,v,Matrix.l2_opNorm_toEuclideanCLM]

theorem unitaryConjugation_norm {d : ℕ}
    (W : Matrix.unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖Unitary.conjStarAlgAut ℂ _ W A‖=‖A‖ := by
  simp only [Unitary.conjStarAlgAut_apply,← Unitary.coe_star]
  rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]



theorem eigenvalues_lower_of_operator_error {d : ℕ} (L ρ : Matrix (Fin d) (Fin d) ℂ)
    (hL : L.IsHermitian) (hρ : ρ.PosSemidef) (η : ℝ) (herror : ‖L-ρ‖ ≤ η) :
    ∀ i, -η ≤ hL.eigenvalues i := by
  let W := hL.eigenvectorUnitary
  let B := Unitary.conjStarAlgAut ℂ _ (star W) ρ
  have hB : B.PosSemidef := by
    simpa only [B,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using
      hρ.mul_mul_conjTranspose_same ((star W : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)
  have hrot : ‖Unitary.conjStarAlgAut ℂ _ (star W) (L-ρ)‖ ≤ η := by
    rw [unitaryConjugation_norm]
    exact herror
  intro i
  have he := (Complex.abs_re_le_norm
    ((Unitary.conjStarAlgAut ℂ _ (star W) (L-ρ)) i i)).trans
    ((entry_norm_le_operatorNorm _ i i).trans hrot)
  have hentry : |hL.eigenvalues i-(B i i).re| ≤ η := by
    simpa only [map_sub,show W=hL.eigenvectorUnitary from rfl,
      hL.conjStarAlgAut_star_eigenvectorUnitary,Matrix.sub_apply,Matrix.diagonal_apply_eq,
      Function.comp_apply,RCLike.ofReal_eq_complex_ofReal,Complex.sub_re,Complex.ofReal_re] using he
  have hb := (Complex.nonneg_iff.mp (hB.diag_nonneg (i := i))).1
  linarith [(abs_le.mp hentry).1]

theorem projectedLS_correction_bound {d : ℕ} (L : Matrix (Fin d) (Fin d) ℂ)
    (hL : L.IsHermitian) (x η : ℝ) (hx : x ∈ Set.Icc 0 η)
    (hlow : ∀ i, -η ≤ hL.eigenvalues i) : ‖projectedLS L hL x-L‖ ≤ η := by
  have hη : 0 ≤ η := hx.1.trans hx.2
  have heq : projectedLS L hL x-L = Unitary.conjStarAlgAut ℂ _ hL.eigenvectorUnitary
      (Matrix.diagonal (fun i => ((max 0 (hL.eigenvalues i-x):ℝ):ℂ))-
        Matrix.diagonal (RCLike.ofReal ∘ hL.eigenvalues)) := by
    rw [map_sub,← hL.spectral_theorem]
    rfl
  rw [heq,unitaryConjugation_norm]
  have hdiag : Matrix.diagonal (fun i => ((max 0 (hL.eigenvalues i-x):ℝ):ℂ))-
      Matrix.diagonal (RCLike.ofReal ∘ hL.eigenvalues) =
      Matrix.diagonal (fun i => ((max 0 (hL.eigenvalues i-x)-hL.eigenvalues i:ℝ):ℂ)) := by
    ext i j
    by_cases hij : i=j <;> simp [Matrix.diagonal_apply,hij]
  rw [hdiag,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hη).mpr
  intro i
  rw [Complex.norm_real,Real.norm_eq_abs]
  apply abs_le.mpr
  by_cases hi : 0 ≤ hL.eigenvalues i-x
  · rw [max_eq_right hi]
    constructor <;> linarith [hx.1,hx.2]
  · rw [max_eq_left (le_of_not_ge hi)]
    constructor <;> linarith [hlow i,hx.1,hx.2]

/-- The operator-norm estimate used in the proof of GKKT20 Proposition 1.
The threshold bound and the lower spectral bound each control the correction
from L to its projected least-squares state. -/
theorem projectedLS_operator_error {d : ℕ} (L ρ : Matrix (Fin d) (Fin d) ℂ)
    (hL : L.IsHermitian) (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ=1)
    (x η : ℝ) (hx : 0 ≤ x)
    (hroot : ∑ i, max 0 (hL.eigenvalues i-x)=1) (herror : ‖L-ρ‖ ≤ η) :
    ‖projectedLS L hL x-ρ‖ ≤ 2*η := by
  have hc := projectedLS_correction_bound L hL x η
    (projectedLS_threshold_bound L ρ hL hρ htrace x η hx hroot herror)
    (eigenvalues_lower_of_operator_error L ρ hL hρ η herror)
  calc
    _ = ‖(projectedLS L hL x-L)+(L-ρ)‖ := by congr 1; abel
    _ ≤ ‖projectedLS L hL x-L‖+‖L-ρ‖ := norm_add_le _ _
    _ ≤ 2*η := by linarith

end HKOT23.GKKT

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT





/-- GKKT20 Lemma 2 for a pure input state (r=1 and zero residual tail). -/
theorem pure_state_trace_distance_le_two_operator {d : ℕ}
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ.PosSemidef) (hσtrace : σ.trace=1) :
    WildeQIT.traceNorm (Matrix.vecMulVec u.ofLp (star u.ofLp)-σ) ≤
      2*‖Matrix.vecMulVec u.ofLp (star u.ofLp)-σ‖ := by
  have hD := (Matrix.posSemidef_vecMulVec_self_star u.ofLp).isHermitian.sub hσ.isHermitian
  apply traceNorm_le_two_operatorNorm_of_positive_unique _ hD
  · rw [Matrix.trace_sub,pureDensity_trace u hu,hσtrace,sub_self]
  · exact pure_sub_positive_eigenvalue_unique u σ hσ hD

end HKOT23.GKKT

end
section
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT













theorem traceNorm_neg {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) :
    WildeQIT.traceNorm (-A)=WildeQIT.traceNorm A := by
  unfold WildeQIT.traceNorm
  rw [Matrix.conjTranspose_neg,neg_mul_neg]



end HKOT23.GKKT

end
section
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT

/-- GKKT20 Proposition 1 for a pure state: projected least squares turns
operator error eta into trace-norm error at most 4 eta. -/
theorem projectedLS_pure_trace_error {d : ℕ}
    (L : Matrix (Fin d) (Fin d) ℂ) (hL : L.IsHermitian)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (x eta : ℝ) (hx : 0 ≤ x)
    (hroot : ∑ i, max 0 (hL.eigenvalues i-x)=1)
    (herror : ‖L-Matrix.vecMulVec u.ofLp (star u.ofLp)‖ ≤ eta) :
    WildeQIT.traceNorm (projectedLS L hL x-Matrix.vecMulVec u.ofLp (star u.ofLp)) ≤ 4*eta := by
  have hs := projectedLS_is_state_of_threshold L hL x hroot
  have hop := projectedLS_operator_error L _ hL (Matrix.posSemidef_vecMulVec_self_star _)
    (pureDensity_trace u hu) x eta hx hroot herror
  have ht := pure_state_trace_distance_le_two_operator u hu (projectedLS L hL x) hs.1 hs.2
  have he : WildeQIT.traceNorm (projectedLS L hL x-Matrix.vecMulVec u.ofLp (star u.ofLp))=
      WildeQIT.traceNorm (Matrix.vecMulVec u.ofLp (star u.ofLp)-projectedLS L hL x) := by
    simpa only [neg_sub] using traceNorm_neg (Matrix.vecMulVec u.ofLp (star u.ofLp)-projectedLS L hL x)
  rw [norm_sub_rev] at ht
  rw [he]
  linarith



end HKOT23.GKKT

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {d : ℕ} (hd : 0 < d)
    (L : Matrix (Fin d) (Fin d) ℂ) (hL : L.IsHermitian) (htrace : L.trace=1) :
    ∃ x : ℝ, 0 ≤ x ∧ (∑ i, max 0 (hL.eigenvalues i-x)=1) ∧
      ∃ v : EuclideanSpace ℂ (Fin d), ‖v‖=1 ∧
        (∃ i : Fin d,
          v=(HKOT23.GKKT.projectedLS_posSemidef L hL x).isHermitian.eigenvectorBasis i ∧
          0 < (HKOT23.GKKT.projectedLS_posSemidef L hL x).isHermitian.eigenvalues i) ∧
        ∀ u : EuclideanSpace ℂ (Fin d), ‖u‖=1 → ∀ eta : ℝ,
          ‖L-Matrix.vecMulVec u.ofLp (star u.ofLp)‖ ≤ eta →
          1-72*eta^2 ≤ ‖inner ℂ u v‖ := by
  obtain ⟨x,hx,hroot,hσ,hσtrace⟩ := HKOT23.GKKT.projectedLS_state_exists L hL htrace
  obtain ⟨i,hmax,hipos,hi1,hnorm⟩ := HKOT23.GKKT.density_leading_eigenvalue_exists hd
    (HKOT23.GKKT.projectedLS L hL x) hσ hσtrace
  let v := hσ.isHermitian.eigenvectorBasis i
  have hv : ‖v‖=1 := hσ.isHermitian.eigenvectorBasis.norm_eq_one i
  have hcol : HKOT23.columnProjector hσ.isHermitian.eigenvectorUnitary.val i=
      Matrix.vecMulVec v.ofLp (star v.ofLp) := by
    ext a b
    simp only [HKOT23.columnProjector,Matrix.vecMulVec,Matrix.of_apply,
      hσ.isHermitian.eigenvectorUnitary_apply]
    rfl
  refine ⟨x,hx,hroot,v,hv,⟨i,rfl,hipos⟩,?_⟩
  intro u hu eta he
  have hPLS := HKOT23.GKKT.projectedLS_pure_trace_error L hL u hu x eta hx hroot he
  have hPure := HKOT23.GKKT.normalized_leading_projector_trace_error (HKOT23.GKKT.projectedLS L hL x) hσ hσtrace
    i hi1 hnorm u hu (4*eta) hPLS
  rw [hcol] at hPure
  have hOverlap := HKOT23.GKKT.overlap_of_pure_trace_error u v hu hv (3*(4*eta)) hPure
  nlinarith
