-- Prove2me | solution 1 for CompanionTheory.D.Upq.Coef.degree_bound_of_hc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:31:39.258229+00:00
-- url     : https://prove2.me/submissions/3552120d-1ad8-421a-8eef-a2d0fbd9fe00

import Mathlib
import Definitions.hex_5b.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianFormalDegree_VUnitInvVal
import Definitions.hex_a3.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuDegG
import Definitions.hex_de.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdCons
import Definitions.hex_12.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportInt
import Definitions.hex_d9.hex_47.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_HeckeCoefficientDegrees_NormDeg
import Definitions.hex_44.hex_14.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_HeckeCoefficientDegrees_DegreeHcOfGoodPresentFamily
import Theorems.hex_e3.hex_2a.Thm_CompanionTheory_D_Upq_Coef_degree_hc_of_good_present_family
import Theorems.hex_2f.hex_60.Thm_CompanionTheory_D_Upq_Coef_normDegree_bound
import Theorems.hex_9e.hex_f3.Thm_CompanionTheory_LimBd_SchurHpk_threeDimData_schurH
import Theorems.hex_ca.hex_32.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_degree_bound_of_holomorphic_continuation
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped InnerProductSpace ENNReal
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.Coef
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] [CompleteSpace Wp] [CompleteSpace Wq]
namespace CompanionTheory.D.Upq.Coef
theorem _root_.solution (p : KB.Pl P Wp Wq) (F : JFam P.k P.r Wp Wq)
    (lam0 : Fin (2 * P.r + P.k + 1) → ℤ)
    (tau : (Fin (2 * P.r + P.k + 1) → ℤ) → Finset (Fin (2 * P.r + P.k + 1)) → ℂ) (c0 q0 : ℕ)
    (H : ℝ) (hc0 : P.r + 1 ≤ c0) (hF : F.Good p.T.base lam0 q0) (hP0 : Present F lam0) :
    PieriDegreeConditions p (pieriDataOfFamily p F lam0 tau c0 q0 H) :=
  degree_bound_of_holomorphic_continuation p F lam0 tau c0 q0 H hc0 (normDegree_bound p F lam0 q0 hF)
    CompanionTheory.LimBd.SchurHpk.threeDimData_schurH (degree_hc_of_good_present_family p F lam0 q0 hF hP0) hF hP0
end CompanionTheory.D.Upq.Coef
