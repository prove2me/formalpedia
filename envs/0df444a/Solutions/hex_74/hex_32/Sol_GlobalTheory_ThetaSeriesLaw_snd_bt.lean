-- Prove2me | solution 1 for GlobalTheory.ThetaSeriesLaw.snd_bt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:37:05.01013+00:00
-- url     : https://prove2.me/submissions/c37967a3-e752-41a5-8dcb-ae53c3ed1730

import Mathlib
import Definitions.hex_5c.hex_85.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SchwartzBruhatMixedFamilies
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_e0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SymplecticAdelicFormBiadditiveAlternatingRationa
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_d7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledThetaSeriesLawAndLevel
import Theorems.hex_e1.hex_a4.Thm_GlobalTheory_ThetaSeriesLaw_map_mul_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_d0.hex_f5.Thm_GlobalTheory_OrientedHeis_snd_symplO
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.SWLaw
open GlobalTheory.Core.Rk.SW
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaSeriesLaw
open Filter Topology
open scoped TensorProduct
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (T : HSp D)
namespace GlobalTheory.ThetaSeriesLaw
theorem _root_.solution {x : Mx D T.rank ρ} (hx : x.map (finPart D) = 0) (y : Mx D T.rank ρ) : (bt d T x y).2 = 0 := by
  have h := GlobalTheory.OrientedHeis.snd_symplO (S := S) (T := T) (x := d.extX T x) (y := d.extY T y)
    (Or.inl (map_mul_zero _ hx _))
  change _ * sndA D.host.F (symplO S T (d.extX T x) (d.extY T y)) = 0
  rw [h, mul_zero]
end GlobalTheory.ThetaSeriesLaw
