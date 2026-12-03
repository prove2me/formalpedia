-- Prove2me | solution 1 for HKOT23.GKKT.uniform_scalar_moments
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:18:07.862261+00:00
-- url     : https://prove2.me/submissions/3cfabfb8-c76f-4d4d-b823-f0b0e755abc3

import Definitions.hex_ae.hex_d4.Def_HKOT23Verified_Def_HKOT23_GKKTScalar
import Definitions.hex_0d.hex_bb.Def_HKOT23Verified_HKOT23PureHaarSupport
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_60.hex_21.Thm_HKOT23_GKKT_abs_pure_trace_pairing_le
import Theorems.hex_2a.hex_ac.Thm_HKOT23_GKKT_haar_tensor_pairing_bound
import Theorems.hex_97.hex_af.Thm_HKOT23_GKKT_integral_uniformLaw_pure
import Theorems.hex_a9.hex_00.Thm_HKOT23_GKKT_pureHaar_unit_support
import Theorems.hex_4f.hex_27.Thm_HKOT23_GKKT_scalarCenter_traceNorm_le_three
import Theorems.hex_2b.hex_fd.Thm_HKOT23_GKKT_scalarObservation_trace_formula
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
attribute [local instance] HKOT23.GKKT.pureHaarSourceMeasurable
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



theorem scalarCenter_isHermitian {d : ℕ} (u z : EuclideanSpace ℂ (Fin d)) :
    (scalarCenter u z).IsHermitian := by
  apply Matrix.IsHermitian.sub (Matrix.posSemidef_vecMulVec_self_star _).isHermitian
  exact Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)







end HKOT23.GKKT

end
section
set_option autoImplicit false
open InnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace HKOT23





set_option backward.isDefEq.respectTransparency false in
theorem trace_vecMulVec_mul {d : ℕ} (u v : EuclideanSpace ℂ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (Matrix.vecMulVec u.ofLp (star v.ofLp)*A) =
      inner ℂ v ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) A u) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.vecMulVec,
    Matrix.of_apply,EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec,dotProduct,Pi.star_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end HKOT23

end
section
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT

theorem pure_trace_pairing_nonneg {d : ℕ} (v : EuclideanSpace ℂ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.PosSemidef) :
    0 ≤ (Matrix.trace (Matrix.vecMulVec v.ofLp (star v.ofLp)*A)).re := by
  rw [HKOT23.trace_vecMulVec_mul,EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM,
    dotProduct_comm]
  exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v.ofLp)).1



theorem scalarObservation_abs_power_le {d : ℕ} (u z v : EuclideanSpace ℂ (Fin d))
    (hv : ‖v‖=1) (p : ℕ) :
    |scalarObservation u z v|^p ≤ ((d:ℝ)+1)^p *
      (Matrix.trace (Matrix.vecMulVec v.ofLp (star v.ofLp)*CFC.abs (scalarCenter u z))).re^p := by
  rw [scalarObservation_trace_formula u z v hv,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)+1),mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
    (abs_pure_trace_pairing_le v _ (scalarCenter_isHermitian u z)) p) (by positivity)

end HKOT23.GKKT

end
section
set_option autoImplicit false

namespace HKOT23.GKKT

/-- Combinatorial prefactor estimate in GKKT20, Section X.D, proof of Lemma 4. -/
theorem moment_prefactor_nat (s p : ℕ) :
    (s+1)*(s+2)^p ≤ (s+1+p).choose (p+1) * (p+1).factorial := by
  apply (mul_le_mul_iff_left₀ (Nat.factorial_pos s)).mp
  have h := @Nat.factorial_mul_pow_le_factorial (s+1) p
  have hc := Nat.choose_mul_factorial_mul_factorial
    (show p+1 ≤ s+1+p by omega)
  have hsub : s+1+p-(p+1)=s := by omega
  rw [hsub] at hc
  rw [← hc,Nat.factorial_succ] at h
  simpa only [show s+1+1=s+2 by omega,mul_assoc,mul_comm,mul_left_comm] using h

/-- The elementary factorial bound used at the end of the same proof. -/
theorem successor_le_three_mul_two_pow (p : ℕ) (hp : 2 ≤ p) :
    p+1 ≤ 3*2^(p-2) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hp
  induction q with
  | zero => norm_num
  | succ q ih =>
    have hi := ih (by omega)
    have he : 2+(q+1)-2=(2+q-2)+1 := by omega
    rw [he,pow_succ]
    nlinarith

theorem moment_prefactor (d p : ℕ) (hd : 0 < d) :
    (d:ℝ)*((d:ℝ)+1)^p / ((d+p).choose (p+1):ℝ) ≤ ((p+1).factorial:ℝ) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hd)
  have h := moment_prefactor_nat s p
  have hc : 0 < ((s+1+p).choose (p+1):ℝ) := by
    exact_mod_cast Nat.choose_pos (show p+1 ≤ s+1+p by omega)
  apply (div_le_iff₀ hc).mpr
  exact_mod_cast (show (s+1)*(s+2)^p ≤ (p+1).factorial*(s+1+p).choose (p+1) by
    simpa only [Nat.mul_comm] using h)

theorem scalar_moment_constant (p : ℕ) (hp : 2 ≤ p) :
    ((p+1).factorial:ℝ)*(3:ℝ)^p ≤ 27*(6:ℝ)^(p-2)*(p.factorial:ℝ) := by
  have h : ((p+1:ℕ):ℝ) ≤ 3*(2:ℝ)^(p-2) := by
    exact_mod_cast successor_le_three_mul_two_pow p hp
  calc
    _ = ((p+1:ℕ):ℝ)*(3:ℝ)^p*(p.factorial:ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    _ ≤ (3*(2:ℝ)^(p-2))*(3:ℝ)^p*(p.factorial:ℝ) := by gcongr
    _ = _ := by
      obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hp
      simp only [Nat.add_sub_cancel_left,pow_add,
        show (6:ℝ)^q=(2:ℝ)^q*(3:ℝ)^q by rw [← mul_pow]; norm_num]
      ring

/-- Numeric last step of GKKT20 Lemma 4. The premise is the symmetric-
projector integral bound from that proof, which is not asserted here. -/
theorem scalar_moment_bound_of_symmetric_integral (d p : ℕ) (hd : 0 < d)
    (hp : 2 ≤ p) (M : ℝ)
    (hM : M ≤ (d:ℝ)*((d:ℝ)+1)^p / ((d+p).choose (p+1):ℝ)*(3:ℝ)^p) :
    M ≤ 27*(6:ℝ)^(p-2)*(p.factorial:ℝ) := by
  exact hM.trans ((mul_le_mul_of_nonneg_right (moment_prefactor d p hd)
    (by positivity)).trans (scalar_moment_constant p hp))

end HKOT23.GKKT

end
section
set_option autoImplicit false
open MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (outer pureHaar HaarBasis)

/-- The positive-operator Haar integral occurring in GKKT20 Lemma 4,
specialized to the pure input required by HKOT23 C.1. -/
theorem haar_absolute_center_integral {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u z : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (hz : ‖z‖=1) (p : ℕ) :
    ‖∫ v, Matrix.trace (outer v*Matrix.vecMulVec u.ofLp (star u.ofLp))*
      (Matrix.trace (outer v*CFC.abs (scalarCenter u z)))^p ∂pureHaar H‖ ≤
      (1/((d+p).choose (p+1):ℝ))*(3:ℝ)^p := by
  apply haar_tensor_pairing_bound hd H _ _ (Matrix.posSemidef_vecMulVec_self_star _)
    (Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg _)) (pureDensity_trace u hu)
  change WildeQIT.traceNorm (scalarCenter u z) ≤ 3
  exact scalarCenter_traceNorm_le_three u z hu hz

/-- The full numerical bound for the positive Haar integrand, before the
change of measure to the uniform POVM. -/
theorem scaled_haar_absolute_center_integral {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u z : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (hz : ‖z‖=1)
    (p : ℕ) (hp : 2 ≤ p) :
    (d:ℝ)*((d:ℝ)+1)^p *
      ‖∫ v, Matrix.trace (outer v*Matrix.vecMulVec u.ofLp (star u.ofLp))*
        (Matrix.trace (outer v*CFC.abs (scalarCenter u z)))^p ∂pureHaar H‖ ≤
      27*(6:ℝ)^(p-2)*(p.factorial:ℝ) := by
  apply scalar_moment_bound_of_symmetric_integral d p hd hp
  have h := mul_le_mul_of_nonneg_left
    (haar_absolute_center_integral hd H u z hu hz p)
    (show 0 ≤ (d:ℝ)*((d:ℝ)+1)^p by positivity)
  simpa only [div_eq_mul_inv,one_mul,mul_assoc] using h

end HKOT23.GKKT

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (outer pureHaar uniformLaw HaarBasis)



theorem continuous_outer_trace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Continuous (fun v : Fin d → ℂ => Matrix.trace (outer v*A)) := by
  simp only [outer,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  fun_prop

theorem pure_trace_pairing_eq_re {d : ℕ} (v : Fin d → ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.PosSemidef) :
    Matrix.trace (outer v*A)=((Matrix.trace (outer v*A)).re:ℂ) := by
  have hn : 0 ≤ Matrix.trace (outer v*A) := by
    change 0 ≤ Matrix.trace (Matrix.vecMulVec v (star v)*A)
    rw [HKOT23.trace_vecMulVec_mul (WithLp.toLp 2 v) (WithLp.toLp 2 v),
      EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM,dotProduct_comm]
    exact hA.dotProduct_mulVec_nonneg v
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using (Complex.nonneg_iff.mp hn).2.symm





end HKOT23.GKKT

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis pureHaar)






/-- Continuous observables are integrable under the pure-state Haar law,
since the law is the image of the compact unitary group. -/
theorem integrable_pureHaar_continuous {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : (Fin d → ℂ) → E} (hf : Continuous f) : Integrable f (pureHaar H) := by
  letI : IsProbabilityMeasure H.law := H.probability
  have hc : Continuous (fun U : IncoherentPurity.Adaptive.Unitary d =>
    fun i => U.val i ⟨0,hd⟩) := by
    exact continuous_pi (fun i => (continuous_apply (⟨0,hd⟩ : Fin d)).comp
      ((continuous_apply i).comp continuous_subtype_val))
  rw [pureHaar,dif_pos hd]
  apply (integrable_map_measure (μ := H.law) hf.aestronglyMeasurable hc.measurable.aemeasurable).mpr
  exact (hf.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end HKOT23.GKKT

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (outer pureHaar uniformLaw HaarBasis)
attribute [local instance] HKOT23.GKKT.pureHaarSourceMeasurable

theorem solution {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u z : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (hz : ‖z‖=1)
    (p : ℕ) (hp : 2 ≤ p) :
    (∫ v, |HKOT23.GKKT.scalarObservation u z (WithLp.toLp 2 v)|^p
      ∂uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) ≤
      27*(6:ℝ)^(p-2)*(p.factorial:ℝ) := by
  let rho := Matrix.vecMulVec u.ofLp (star u.ofLp)
  let B := CFC.abs (HKOT23.GKKT.scalarCenter u z)
  have hrho : rho.PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg _)
  have hcont : Continuous (fun v : Fin d → ℂ =>
      Matrix.trace (outer v*rho)*(Matrix.trace (outer v*B))^p) :=
    (HKOT23.GKKT.continuous_outer_trace rho).mul ((HKOT23.GKKT.continuous_outer_trace B).pow p)
  have hint := HKOT23.GKKT.integrable_pureHaar_continuous hd H hcont
  have hreal (v : Fin d → ℂ) :
      (Matrix.trace (outer v*rho)*(Matrix.trace (outer v*B))^p).re =
        (Matrix.trace (outer v*rho)).re*(Matrix.trace (outer v*B)).re^p := by
    rw [HKOT23.GKKT.pure_trace_pairing_eq_re v rho hrho,HKOT23.GKKT.pure_trace_pairing_eq_re v B hB]
    simp only [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [HKOT23.GKKT.integral_uniformLaw_pure]
  calc
    _ ≤ ∫ v, (d:ℝ)*((d:ℝ)+1)^p *
        (Matrix.trace (outer v*rho)*(Matrix.trace (outer v*B))^p).re ∂pureHaar H := by
      apply integral_mono_ae
      · apply HKOT23.GKKT.integrable_pureHaar_continuous hd H
        apply Continuous.mul (continuous_const.mul (Complex.continuous_re.comp (HKOT23.GKKT.continuous_outer_trace rho)))
        unfold HKOT23.GKKT.scalarObservation
        fun_prop
      · exact hint.re.const_mul _
      · filter_upwards [HKOT23.GKKT.pureHaar_unit_support hd H] with v hv
        rw [hreal]
        have h := mul_le_mul_of_nonneg_left (HKOT23.GKKT.scalarObservation_abs_power_le u z
          (WithLp.toLp 2 v) hv p) (mul_nonneg (Nat.cast_nonneg d)
            (HKOT23.GKKT.pure_trace_pairing_nonneg (WithLp.toLp 2 v) rho hrho))
        dsimp only [B] at *
        have ho : Matrix.vecMulVec v (star v)=outer v := rfl
        rw [ho] at h
        simpa only [rho,mul_assoc,mul_comm,mul_left_comm] using h
    _ = (d:ℝ)*((d:ℝ)+1)^p *
        (∫ v, Matrix.trace (outer v*rho)*(Matrix.trace (outer v*B))^p ∂pureHaar H).re := by
      rw [integral_const_mul]
      congr 1
      exact integral_re hint
    _ ≤ (d:ℝ)*((d:ℝ)+1)^p *
        ‖∫ v, Matrix.trace (outer v*rho)*(Matrix.trace (outer v*B))^p ∂pureHaar H‖ := by
      exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity)
    _ ≤ _ := HKOT23.GKKT.scaled_haar_absolute_center_integral hd H u z hu hz p hp
