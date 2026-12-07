-- Prove2me | solution 2 for GlobalTheory.WeightProbe.inVVw_iff_of_not_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:38:56.961632+00:00
-- url     : https://prove2.me/submissions/47c729a7-a4e3-4ef5-a508-5d0769d874e9

import Mathlib
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_9a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PowEqOneOfLocalLift
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_70.hex_b4.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_ExistsDimOne
import Definitions.hex_b4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyLevelOfIsAlgClosed
import Definitions.hex_58.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymLiftGlobal
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Definitions.hex_36.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FunEqZeroOfAffine
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_InVVwIffOfNotTorsion
import Theorems.hex_d6.hex_b6.Thm_GlobalTheory_WeightProbe_pow_eq_one_of_section
import Theorems.hex_53.hex_3c.Thm_GlobalTheory_WeightProbe_exists_section_top
import Theorems.hex_17.hex_72.Thm_GlobalTheory_PairingLawsCompare_theta_pt_pow
import Theorems.hex_14.hex_f4.Thm_GlobalTheory_VVRank_isPullSec_pullS
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.WeightProbe
variable {S : Scheme.{0}}
namespace GlobalTheory.WeightProbe
theorem _root_.solution (P : PolAV S) (N m : ℕ) {T : Over S} {I : Type} (h : I → (T ⟶ P.A))
    (hh : ∀ i, h i ^ N ≠ 1) (χ : I → Γ(T.left, ⊤)ˣ) (s : LB.Sec (LPow P.A P.L N T)) :
    InVVw P N m h χ s ↔ Odd N ∧ IsUnit (N : Γ(T.left, ⊤)) ∧ InVV P N m s := by
  refine ⟨fun H => ⟨H.1, H.2.1, H.2.2.1⟩, fun ⟨a, b, c⟩ => ⟨a, b, c, fun p => ⟨⊤, trivial, _,
    VVRank.isPullSec_pullS P.A N (overResι ⊤) s, fun i U s' hU _ => ?_⟩⟩⟩
  obtain ⟨v, e⟩ := exists_section_top T
  exact absurd (pow_eq_one_of_section _ v e (h i) N
    (hU.pt_eq ▸ PairingLawsCompare.theta_pt_pow P N U)) (hh i)
end GlobalTheory.WeightProbe
