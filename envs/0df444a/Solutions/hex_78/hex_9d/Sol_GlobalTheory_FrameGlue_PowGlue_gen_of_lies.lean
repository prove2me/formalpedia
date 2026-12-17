-- Prove2me | solution 1 for GlobalTheory.FrameGlue.PowGlue.gen_of_lies
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:42:50.725465+00:00
-- url     : https://prove2.me/submissions/55bd4836-2f3e-4475-b841-da27c7ed0a60

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsAtOfNorms
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_37.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowOfFramesTriv
import Definitions.hex_be.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFiniteIndex
import Definitions.hex_e6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalCoordinatesExtendProjectiveSpace
import Definitions.hex_a1.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverFunctionFieldMapEq
import Definitions.hex_88.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullback
import Definitions.hex_96.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionExtendsRegularStatement
import Definitions.hex_b4.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionUnitsGenericOpen
import Theorems.hex_8f.hex_23.Thm_GlobalTheory_FrameGlue_PowGlue_eq_gen_of_specializes
import Theorems.hex_75.hex_38.Thm_GlobalTheory_CoverNorm_Isom_j_gen_specializes
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a0.hex_a2.Thm_GlobalTheory_Mean4O_CoverHt_isPreimmersion_j
import Theorems.hex_19.hex_ec.Thm_GlobalTheory_Mean4O_RootLine_isPreimmersion_j
import Theorems.hex_56.hex_96.Thm_GlobalTheory_Mean4O_RootLine_j_gen_specializes
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_f3.hex_f7.Thm_GlobalTheory_TrueGeo_SmallSec_isPreimmersion_j
import Theorems.hex_13.hex_64.Thm_GlobalTheory_TrueGeo_SmallSec_j_gen_specializes
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameGlue GlobalTheory.FrameGlue.PowGlue
open GlobalTheory.TrueGeo.SmallSec
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
namespace GlobalTheory.FrameGlue.PowGlue
theorem _root_.solution (V V' : Cover Y) (π : V'.X ⟶ V.X) (hπ : π (genericPoint V'.X) ⤳ genericPoint V.X)
    (g : V'.G ⟶ V.G) (hgj : g ≫ V.j = V'.j ≫ π) : g (genericPoint V'.G) = genericPoint V.G := by
  have := RootLine.isPreimmersion_j V
  apply V.j.isEmbedding.injective
  have e1 : V.j (g (genericPoint V'.G)) = π (V'.j (genericPoint V'.G)) := by
    rw [← Scheme.Hom.comp_apply, hgj, Scheme.Hom.comp_apply]
  rw [e1, eq_gen_of_specializes (RootLine.j_gen_specializes V'), eq_gen_of_specializes hπ,
    eq_gen_of_specializes (RootLine.j_gen_specializes V)]
end GlobalTheory.FrameGlue.PowGlue
