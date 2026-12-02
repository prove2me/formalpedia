-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLC.om_N3xM_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:05:31.910304+00:00
-- url     : https://prove2.me/submissions/dbc74786-1be0-467e-ada8-501684d863aa

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_f1.hex_5f.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorAbsoluteOfExplicit
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_f0.hex_bf.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BFCell
import Definitions.hex_54.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmpCofLPd
import Definitions.hex_a5.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvMulVecOfFixedVector
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_93.hex_5b.Thm_Formalism_FourierDecayAlt_P_Qx2_herm_uh
import Theorems.hex_8f.hex_77.Thm_Formalism_FourierDecayAlt_Q_TInvW_herm_uh
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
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
namespace Formalism.FourierDecayAlt.P.TLC
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
private lemma herm_swap_eq_zero_of_eq_zero (v w : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) w v = conj (herm (Hpk k r) v w) := by
  have hH : (Hpk k r)ᴴ = Hpk k r := (hpkFacts k r).1
  unfold herm
  rw [← Complex.star_def, ← star_dotProduct_star, star_star, Matrix.star_mulVec, hH,
    ← Matrix.dotProduct_mulVec]
end
end Formalism.FourierDecayAlt.P.TLC
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.P.TLC
end Formalism.FourierDecayAlt.P
end

set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLC
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLC
theorem _root_.solution {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq) {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hg : g ∈ UH (Hpk k r)) : HermitianLatticeCounting.ExpansionTerms.formalDeterminantVectorOnGroup k r Bs.z Bs.z' g = g⁻¹ *ᵥ D.cofL Bs g := by
  have hd : IsUnit g.det := Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh hg
  have hZ : ∀ a b, herm (Hpk k r) (g⁻¹ *ᵥ fvec k r Bs.z a) (fvec k r Bs.z' b) =
      starRingEnd ℂ (Zhat k r Bs.z Bs.z' g a b) := by
    intro a b
    rw [← Formalism.FourierDecayAlt.P.Qx2.herm_uh hg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec,
      herm_swap_eq_zero_of_eq_zero]
    rfl
  have hM : (Matrix.of fun a b => herm (Hpk k r) (g⁻¹ *ᵥ fvec k r Bs.z a) (fvec k r Bs.z' b)) =
      (Zhat k r Bs.z Bs.z' g).map (starRingEnd ℂ) := by
    ext a b
    simp [hZ]
  unfold HermitianLatticeCounting.ExpansionTerms.formalDeterminantVectorOnGroup D.cofL
  rw [hM, show ((Zhat k r Bs.z Bs.z' g).map (starRingEnd ℂ)).adjugate =
      (Zhat k r Bs.z Bs.z' g).adjugate.map (starRingEnd ℂ) from
      (RingHom.map_adjugate (starRingEnd ℂ) _).symm, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mulVec_smul]
  rfl
end Formalism.FourierDecayAlt.P.TLC
