-- Prove2me | solution 1 for GlobalTheory.LogResCurv.listForm_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:14:32.138509+00:00
-- url     : https://prove2.me/submissions/4ff1087a-50f5-4e0b-9d37-0f789294402a

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_ca.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExists
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshPullbackHolomorphic
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic
import Definitions.hex_00.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveAtlasPositivePotential
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBdPullbackBoundary
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBound
import Theorems.hex_8d.hex_cd.Thm_GlobalTheory_LogResCurv_pshOff_of_isPsh
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open ReciprocityTheory.AnForm.P GlobalTheory.Mean4O
open scoped ENNReal
open GlobalTheory GlobalTheory.LogResCurv
noncomputable section
variable {e : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace GlobalTheory.LogResCurv
theorem _root_.solution (B : FinHolAtlas e Y) {Z : Set Y} {r : Y → ℝ} {Om θ : LocPot Y} {K : ℝ} {u : Y → ℝ}
    (hθ : IsPotential B θ) (h1 : IsPsh B (Om.rsmul K + θ)) (h2 : IsPsh B (Om.rsmul K + θ.rsmul (-1)))
    (hu : B.Smooth u) (hb : ∀ x, x ∉ Z → -(K * Real.log (r x)) ≤ u x ∧ u x ≤ 0)
    (hp : IsPsh B (θ + LocPot.ofFun u)) : ListForm B Z r Om K (θ + LocPot.ofFun u) :=
  ⟨θ, u, rfl, hθ, h1, h2, fun j => (hu j).mono fun _ hy => ⟨hy.1, trivial⟩, hb, Or.inl hu,
    pshOff_of_isPsh B Z _ hp⟩
end GlobalTheory.LogResCurv
