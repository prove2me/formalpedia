-- Prove2me | solution 1 for GlobalTheory.Core.Rk.SchLaws.chr_gramOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T17:39:10.703321+00:00
-- url     : https://prove2.me/submissions/bc285346-dd32-4520-a803-ab29ccde6090

import Mathlib
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_9e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedModelFormulasWittSourceProof
import Definitions.hex_72.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchrodingerFunctionUnitaryLeviRadicalActions
import Theorems.hex_54.hex_ee.Thm_GlobalTheory_AutFunCompare_adj_mul
import Theorems.hex_bb.hex_d6.Thm_GlobalTheory_CartanTrace_adj_mul
import Theorems.hex_11.hex_9a.Thm_GlobalTheory_FockCompare_IsCart_adj_mul
import Theorems.hex_87.hex_7e.Thm_GlobalTheory_HalfDecomp_adj_mul
import Theorems.hex_8e.hex_30.Thm_GlobalTheory_Ker_ONBasis_adj_mul
import Theorems.hex_b6.hex_f1.Thm_GlobalTheory_MixModel_HypDec_symplOH_extX_extY
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_aa.hex_bb.Thm_GlobalTheory_TowerForm_adj_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_mul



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
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.SchLaws
variable {D : D7}
namespace GlobalTheory.Core.Rk.SchLaws
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (A B : HSp D) (x : Mx D B.rank A.rank) (c : skewA D A.rank) :
    chr ψ (gramOf B x) c = ψ ((dblDec A).qS B c x) := by
  rw [chr, HypDec.qS, HypDec.symplOH_extX_extY, pairS, adj_mul, mem_skewA.1 c.2, Matrix.mul_assoc, Matrix.neg_mul,
    Matrix.trace_neg, map_neg (trHalf D), Matrix.trace_mul_comm, gramOf]
end GlobalTheory.Core.Rk.SchLaws
