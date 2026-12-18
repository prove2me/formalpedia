-- Prove2me | solution 1 for GlobalTheory.RowEx.Carry.cosSetGen_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:15:04.459413+00:00
-- url     : https://prove2.me/submissions/93a05716-bd1a-4358-bb92-d0a0e5e1135c

import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_ee.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetSameLocalCosetSetsOtherBaseLatticeStatement
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_08.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TransferFlip
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
noncomputable section
open GlobalTheory GlobalTheory.RowEx GlobalTheory.RowEx.Carry
open GlobalTheory.FunObj Matrix GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames ValuativeRel
open scoped TensorProduct nonZeroDivisors Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
namespace GlobalTheory.RowEx.Carry
theorem _root_.solution {D : D7} (w : Pl D.host.E) {X1 X1' X0 X0' : LSp D} (h1 : X1' = X1) (h0 : X0' = X0)
    {b1 : GL (Fin X1.sp.rank) (Formalism.IndefR.Lev.EAf D)} {b1' : GL (Fin X1'.sp.rank) (Formalism.IndefR.Lev.EAf D)} (hb1 : HEq b1' b1)
    {b0 : GL (Fin X0.sp.rank) (Formalism.IndefR.Lev.EAf D)} {b0' : GL (Fin X0'.sp.rank) (Formalism.IndefR.Lev.EAf D)} (hb0 : HEq b0' b0)
    {e e' : ℕ} (he : e' = e) {𝔪 𝔪' : Ideal (𝓞 D.host.E)} (hm : 𝔪' = 𝔪) {n1 n0 : ℕ} (r1 : n1 = X1.sp.rank)
    (r0 : n0 = X0.sp.rank) (r1' : n1 = X1'.sp.rank) (r0' : n0 = X0'.sp.rank) {κ : Cos X1.lat X0.lat 𝔪}
    {κ' : Cos X1'.lat X0'.lat 𝔪'} (hκ : HEq κ' κ) :
    cosSetGen w X1' X0' b1' b0' e' 𝔪' r1' r0' κ' = cosSetGen w X1 X0 b1 b0 e 𝔪 r1 r0 κ := by
  subst h1 h0 he hm
  cases hb1
  cases hb0
  cases hκ
  rfl
end GlobalTheory.RowEx.Carry
