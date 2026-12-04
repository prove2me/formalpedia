-- Prove2me | solution 1 for GlobalTheory.lawsFieldsSeparately
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:54:48.627184+00:00
-- url     : https://prove2.me/submissions/0068d124-0655-4e8e-9f73-087d8ae653a0

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Theorems.hex_37.hex_d9.Thm_GlobalTheory_AbLaw_FromCube_charPair
import Theorems.hex_9a.hex_8d.Thm_GlobalTheory_AbLaw_FromCube_cube
import Theorems.hex_f6.hex_ec.Thm_GlobalTheory_AbLaw_FromCube_kerPow
import Theorems.hex_9c.hex_d8.Thm_GlobalTheory_AbLaw_FromCube_mulPull
import Theorems.hex_2b.hex_27.Thm_GlobalTheory_AbLaw_FromCube_square
import Theorems.hex_d8.hex_33.Thm_GlobalTheory_AbLaw_FromCube_symLift
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_97.hex_1f.Thm_GlobalTheory_AbLaw_FromCube_weilNondeg
import Theorems.hex_3e.hex_00.Thm_GlobalTheory_PairingLevels_Rep_cube
import Theorems.hex_03.hex_44.Thm_GlobalTheory_PsiSpread_Extends_cube
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample
import Theorems.hex_f9.hex_1e.Thm_GlobalTheory_allSixLaws
import Theorems.hex_fd.hex_3f.Thm_GlobalTheory_smoothDense


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory
open CategoryTheory AlgebraicGeometry
namespace GlobalTheory
namespace _root_.GlobalTheory
theorem _root_.solution :
    _root_.ReciprocityTheory.ChartRestriction.G.Out.GlobalSectionsRankAlgClosed ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.SecBaseChangeSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.AmpleSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.KerPowSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.MulPullSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.MulNSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.CubeSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.SquareSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.RigiditySt ∧
      _root_.ReciprocityTheory.ChartRestriction.G.Out.WeilSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.WeilNondegSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.SymLiftSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.IrredSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.GoodPtSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.SerreSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.GlobalFnsSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.PolBaseChangeSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.QuotientSt ∧
      _root_.ReciprocityTheory.ChartRestriction.G.Out.SecBaseChangeAnySt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.SecTwistSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.CharPairSt ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.SmoothDenseSt := by
  obtain ⟨h₁, h₂, -⟩ := _root_.GlobalTheory.allSixLaws
  exact ⟨h₁.globalSectionsRank, h₁.secBaseChange, h₁.ample, h₁.kerPow, h₁.mulPull, h₁.mulN, h₁.cube,
    h₁.square, h₁.rigidity, h₁.weil, h₁.weilNondeg, h₁.symLift, h₁.irred, h₁.goodPt, h₁.serre,
    h₁.globalFns, h₁.polBaseChange, h₁.quotient, h₂.secBaseChangeAny, h₂.secTwist, h₂.charPair,
    h₂.smoothDense⟩
end _root_.GlobalTheory
end GlobalTheory
