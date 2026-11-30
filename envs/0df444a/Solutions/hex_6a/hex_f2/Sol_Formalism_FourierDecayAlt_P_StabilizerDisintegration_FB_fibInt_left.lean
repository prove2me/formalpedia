-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.FB.fibInt_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:29:17.797302+00:00
-- url     : https://prove2.me/submissions/dd3685c7-d991-4a92-92ff-941b83d24f39

import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Definitions.hex_7f.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCharacterOneOfProduct
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_6b.hex_de.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_isUnit_N
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val


section
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.FB
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
private theorem measurePreserving_lmulE_of_isHaarOn {U : Set (B.Mat k r)} {μ : Measure (Mt k r)} (h : B.IsHaarOn U μ)
    {a : B.Mat k r} (ha : a ∈ U) (hdet : IsUnit a.det) : MeasurePreserving (lmulE a hdet) μ μ :=
  ⟨(lmulE a hdet).measurable, h.left a ha⟩
variable (S : B.RealPlaceData k r Wp Wq)
end
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.FB
end

set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.FB
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.FB
theorem _root_.solution (Bs : B.RealPlaceData k r Wp Wq) {μ0 μ0' : Measure (Mt k r)}
    (hμ0 : B.IsHaarOn (C2.N0set k r Bs.z) μ0) (hμ0' : B.IsHaarOn (C2.N0set k r Bs.z') μ0')
    (F : B.Mat k r → (Wq →L[ℂ] Wp)) (g : B.Mat k r) {n1 : B.Mat k r} (hn1 : n1 ∈ C2.N0set k r Bs.z) :
    PBI.fibInt Bs μ0 μ0' F (n1⁻¹ * g) = PBI.fibInt Bs μ0 μ0' F g := by
  have hdet : IsUnit n1.det := Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.isUnit_N hn1.1
  haveI := Formalism.FourierDecayAlt.P.B7.sf Bs.haarW
  haveI := Formalism.FourierDecayAlt.P.B7.sf Bs.haarW'
  haveI := Formalism.FourierDecayAlt.P.B7.sf hμ0
  haveI := Formalism.FourierDecayAlt.P.B7.sf hμ0'
  let e : B.SS k r ≃ᵐ B.SS k r :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (lmulE n1 hdet))
      (MeasurableEquiv.refl _)
  have he : MeasurePreserving e ((Bs.μW.prod μ0).prod (Bs.μW'.prod μ0'))
      ((Bs.μW.prod μ0).prod (Bs.μW'.prod μ0')) :=
    ((MeasurePreserving.id Bs.μW).prod (measurePreserving_lmulE_of_isHaarOn hμ0 hn1 hdet)).prod
      (MeasurePreserving.id (Bs.μW'.prod μ0'))
  have key : ∀ p : B.SS k r, B.rho Bs (e p) F g = B.rho Bs p F (n1⁻¹ * g) := by
    intro p
    have hs : B.sgs (e p) g = B.sgs p (n1⁻¹ * g) := by
      show (Matrix.of p.1.1)⁻¹ * (n1 * Matrix.of p.1.2)⁻¹ * g * Matrix.of p.2.2 * Matrix.of p.2.1 = _
      simp only [B.sgs, Matrix.mul_inv_rev, Matrix.mul_assoc]
    show (Bs.π (Matrix.of p.1.1)).comp ((F (B.sgs (e p) g)).comp (Bs.π' (Matrix.of p.2.1)⁻¹)) = _
    rw [hs]
    rfl
  unfold PBI.fibInt
  calc ∫ p, B.rho Bs p F (n1⁻¹ * g) ∂((Bs.μW.prod μ0).prod (Bs.μW'.prod μ0'))
      = ∫ p, B.rho Bs (e p) F g ∂((Bs.μW.prod μ0).prod (Bs.μW'.prod μ0')) := by
        exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => (key p).symm)
    _ = _ := he.integral_comp' (fun p => B.rho Bs p F g)
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.FB
