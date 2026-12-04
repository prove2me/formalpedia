-- Prove2me | solution 1 for GlobalTheory.LogResCurv.psh_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:05:21.878534+00:00
-- url     : https://prove2.me/submissions/fc76cb61-5f6c-45f0-af17-a160f8420eda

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
import Theorems.hex_97.hex_da.Thm_GlobalTheory_PotOsc_isPsh_congr
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_4d.hex_24.Thm_ReciprocityTheory_AnForm_M_isPshAdd
import Theorems.hex_67.hex_b3.Thm_ReciprocityTheory_AnForm_M_isPshRsmul
import Theorems.hex_9f.hex_79.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_congr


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
theorem _root_.solution (B : FinHolAtlas e Y) {Om P : LocPot Y}
    (hO : IsPotential B Om) (hOp : IsPsh B Om) (hP : IsPotential B P) {C C' : ℝ}
    (h : IsPsh B (Om.rsmul C + P)) (hC : C ≤ C') : IsPsh B (Om.rsmul C' + P) := by
  have h1 := isPshAdd B (Om.rsmul (C' - C)) (Om.rsmul C + P) (isPotentialRsmul B _ Om hO)
    (isPotentialAdd B _ _ (isPotentialRsmul B _ Om hO) hP) (isPshRsmul B _ Om (by linarith) hO hOp) h
  refine TailBoundAlt.isPsh_congr B _ _ h1 (fun x z hz => ⟨hz.1, hz.1, hz.2⟩) ?_
  funext x z
  show C' * Om.φ x z + P.φ x z = (C' - C) * Om.φ x z + (C * Om.φ x z + P.φ x z)
  ring
end GlobalTheory.LogResCurv
