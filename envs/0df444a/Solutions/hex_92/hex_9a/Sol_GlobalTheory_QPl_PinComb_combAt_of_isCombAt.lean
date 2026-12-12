-- Prove2me | solution 1 for GlobalTheory.QPl.PinComb.combAt_of_isCombAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T05:05:20.255928+00:00
-- url     : https://prove2.me/submissions/d33a708a-149b-4040-b618-23c344dd3fe1

import Mathlib
import Definitions.hex_19.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColNone
import Definitions.hex_fd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPlaceNormalisedCombinationsPreserveThetaFun
import Definitions.hex_67.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixSupportedSplitPlaceOfIsHalfConjSum
import Definitions.hex_f3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationDisjointPlacesCommuteVacua
import Definitions.hex_dc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryJointTwistValue
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_04.hex_ef.Thm_Formalism_L2_DIV_DivTied3_ofSplit
import Theorems.hex_23.hex_f7.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorLiftingHypotheses_fld
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_80.hex_75.Thm_GlobalTheory_FinPl_SplitHalfSuppImp_mxAt_of_isHalf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.AdForm GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Fam GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SplitWeil
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] GlobalTheory.Fam.GeoAll.fld GlobalTheory.Fam.GeoAll.val GlobalTheory.Fam.GeoAll.top GlobalTheory.Fam.GeoAll.loc
set_option genSizeOfSpec false
set_option genInjectivity false
noncomputable section
open GlobalTheory GlobalTheory.QPl GlobalTheory.QPl.PinComb
variable {D : D7} {c : Comm D}
namespace GlobalTheory.QPl.PinComb
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    {q : GlobalTheory.FinPl.SplitPt D k} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {FS : Frame k S.rank Y'} {FT : Frame k T.rank Y}
    {e : WO S T →₀ ℂ} {Ξ : Matrix Y Y' k → ℂ} (h : (ofSplit q).IsCombAt ψ FS FT e Ξ) : GlobalTheory.FinPl.CombAt (· = q.v) e :=
  fun u hu => GlobalTheory.FinPl.SplitHalfSuppImp.mxAt_of_isHalf D k q u (h.1 u hu)
end GlobalTheory.QPl.PinComb
