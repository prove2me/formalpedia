-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ringKrullDim_segreLift_eba790414fcc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:17:09.017877+00:00
-- url     : https://prove2.me/submissions/0adfc33c-df07-4e76-88ea-b8921051d5d2

import Mathlib
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_0f.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailTer
import Definitions.hex_28.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimSegreLift
import Theorems.hex_f2.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isAlgebraic_segreLift_09183572614d
import Theorems.hex_24.hex_e5.Thm_GroundTheory_Arith_Abelian_Jacobian_exists_ringKrullDim_eq_trdeg
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Arith_Abelian_Jacobian_ringKrullDim_eq_trdeg
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsRelevant)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type}
open Algebra
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution [∀ k, Fintype (ι k)] [DecidableEq K] (W : Ideal (MRing ι F))
    [W.IsPrime] (hrel : IsRelevant W) :
    ringKrullDim (MRing (segreIdx ι) F ⧸ RingHom.ker (segreLiftMap ι F W)) =
      ringKrullDim (MRing ι F ⧸ W) + 1 := by
  let _ : ∀ x, Fintype (segreIdx ι x) := fun x => match x with
    | .inl _ => (inferInstance : Fintype (∀ k, ι k))
    | .inr k => (inferInstance : Fintype (ι k))
  let _ := segreLiftAlgebra W
  have : (RingHom.ker (segreLiftMap ι F W)).IsPrime := RingHom.ker_isPrime _
  have : IsScalarTower F (MRing (segreIdx ι) F ⧸ RingHom.ker (segreLiftMap ι F W))
      (Polynomial (MRing ι F ⧸ W)) :=
    IsScalarTower.of_algebraMap_eq fun c =>
      ((Ideal.kerLiftAlg (segreLiftMap ι F W)).commutes c).symm
  have : FaithfulSMul (MRing (segreIdx ι) F ⧸ RingHom.ker (segreLiftMap ι F W))
      (Polynomial (MRing ι F ⧸ W)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Ideal.kerLiftAlg_injective _)
  have := isAlgebraic_segreLift W hrel
  obtain ⟨n, hA, htA⟩ :=
    GroundTheory.Arith.Abelian.Jacobian.exists_ringKrullDim_eq_trdeg F (A := MRing ι F ⧸ W)
  have hP : trdeg F (Polynomial (MRing ι F ⧸ W)) = n + 1 := by
    rw [← trdeg_add_eq F (MRing ι F ⧸ W) (A := Polynomial (MRing ι F ⧸ W)),
      Polynomial.trdeg_of_isDomain, htA]
  have hQ : trdeg F (MRing (segreIdx ι) F ⧸ RingHom.ker (segreLiftMap ι F W)) = n + 1 := by
    have h2 := trdeg_add_eq F (MRing (segreIdx ι) F ⧸ RingHom.ker (segreLiftMap ι F W))
      (A := Polynomial (MRing ι F ⧸ W))
    rw [trdeg_eq_zero (R := MRing (segreIdx ι) F ⧸ RingHom.ker (segreLiftMap ι F W))
      (A := Polynomial (MRing ι F ⧸ W)), add_zero] at h2
    rw [h2, hP]
  rw [GroundTheory.Arith.Abelian.Jacobian.ringKrullDim_eq_trdeg F, hQ, hA]
  simp
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
