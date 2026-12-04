-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.PositiveDimensionTuples.qPos_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:31:31.834231+00:00
-- url     : https://prove2.me/submissions/3b40bc83-73f0-4272-8096-581c8a09b156

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PositiveRowsTuple
import Theorems.hex_95.hex_df.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PositiveDimensionTuples_pos_iff
import Theorems.hex_8f.hex_58.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PositiveDimensionTuples_AtScale_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField IsDedekindDomain Polynomial
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PositiveDimensionTuples
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.PositiveDimensionTuples.factPrime
namespace GlobalTheory.IndefiniteRowSideFullHecke.PositiveDimensionTuples
theorem _root_.solution (h1 : RowsPos) (h2 : DimQEq) : QPos := by
  intro eps
  obtain ⟨x1, h1⟩ := h1 eps
  obtain ⟨x2, h2⟩ := h2 eps
  refine ⟨max x1 x2, fun D hD G _ _ Pl0 T A Ks _ _ _ R F hS hK b => ?_⟩
  rw [pos_iff, h2 D (hD.mono (le_max_right _ _)) G Pl0 T A Ks R F hS hK b]
  exact h1 D (hD.mono (le_max_left _ _)) G Pl0 T A Ks R F hS b
end GlobalTheory.IndefiniteRowSideFullHecke.PositiveDimensionTuples
