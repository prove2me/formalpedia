-- Prove2me | solution 1 for GlobalTheory.IsoBoth.toSgn_omH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:21:31.55517+00:00
-- url     : https://prove2.me/submissions/67b57133-fc5a-439c-90ca-8cba6cce0568

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_6a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomMapApply
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_51.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumTransportSourceRationalIsometry
import Definitions.hex_be.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittHyperbolicRankZeroProjMulEmb
import Definitions.hex_5d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilDatumSignedHomPairTransportIsometries
import Theorems.hex_56.hex_0c.Thm_GlobalTheory_AutFunCounterexample_GA_ext
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf MeasureTheory
open GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
open scoped TensorProduct
open GlobalTheory GlobalTheory.IsoBoth
variable {D : D7} {A A' T : HSp D} (J : IsoMat A A')
namespace GlobalTheory.IsoBoth
theorem _root_.solution (ε : Bool) {S S' T T' : HSp D} (IS : IsoMat S S') (IT : IsoMat T T')
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) :
    GlobalTheory.Grid.WRep.toSgn ε (GlobalTheory.TriMove.omH IS IT om) =
      IT.omT (GlobalTheory.Grid.sgn ε S') (omS (sgnIso ε IS) T (GlobalTheory.Grid.WRep.toSgn ε om)) := by
  refine MonoidHom.ext fun p => LinearMap.ext fun F => funext fun w => ?_
  obtain ⟨g, h⟩ := p
  have e1 : (GlobalTheory.Grid.ofSgn ε S) ((sgnIso ε IS).kap.symm g) = IS.kap.symm (GlobalTheory.Grid.ofSgn ε S' g) :=
    GlobalTheory.AutFunCounterexample.GA_ext S rfl
  have e2 : (fun x : WO S T => F (HMul.hMul IT.aP (HMul.hMul x IS.aQ))) =
      fun x : WO S T => F (HMul.hMul (HMul.hMul IT.aP x) IS.aQ) := funext fun x => by rw [Matrix.mul_assoc]
  show om (IS.kap.symm (GlobalTheory.Grid.ofSgn ε S' g), IT.kap.symm h)
      (fun x : WO S T => F (HMul.hMul (HMul.hMul IT.aP x) IS.aQ))
      (HMul.hMul (HMul.hMul IT.aQ (w : Matrix (Fin T'.rank) (Fin S'.rank) (AE D))) IS.aP : Matrix (Fin T.rank) (Fin S.rank) (AE D)) =
    om ((GlobalTheory.Grid.ofSgn ε S) ((sgnIso ε IS).kap.symm g), IT.kap.symm h)
      (fun x : WO S T => F (HMul.hMul IT.aP (HMul.hMul x IS.aQ)))
      (HMul.hMul (HMul.hMul IT.aQ (w : Matrix (Fin T'.rank) (Fin S'.rank) (AE D))) IS.aP : Matrix (Fin T.rank) (Fin S.rank) (AE D))
  rw [e1, e2]
end GlobalTheory.IsoBoth
