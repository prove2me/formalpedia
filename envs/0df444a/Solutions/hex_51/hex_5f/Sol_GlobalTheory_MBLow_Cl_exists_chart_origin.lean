-- Prove2me | solution 1 for GlobalTheory.MBLow.Cl.exists_chart_origin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T10:18:04.50148+00:00
-- url     : https://prove2.me/submissions/b0326f08-20ad-483b-ba8b-27cd391a60df

import Mathlib
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCharEntireNeZeroAutomorphy
import Definitions.hex_99.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSectionInverseImageBaseProductFunctionStatement
import Definitions.hex_a1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisedMultiplicationPullbackFunctionStatement
import Definitions.hex_69.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymLiftTorsionPointClassicalActionStatement
import Definitions.hex_37.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueTangentLiftEqFirstJetStatement
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_0b.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThJetOfNormalForm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_21.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.Cl
namespace GlobalTheory.MBLow.Cl
theorem _root_.solution (P : PolAV (Sp ℂ)) : ∃ i : P.L.ι, ⊤ ≤ (eSec P.A) ⁻¹ᵁ P.L.U i := by
  have hc := P.isLB.cover
  let p : (Sp ℂ) := default
  have hp : (eSec P.A) p ∈ (⨆ i, P.L.U i) := by rw [hc]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hp
  refine ⟨i, fun q _ => ?_⟩
  have : q = p := Subsingleton.elim (α := Sp ℂ) _ _
  rw [this]; exact hi
end GlobalTheory.MBLow.Cl
