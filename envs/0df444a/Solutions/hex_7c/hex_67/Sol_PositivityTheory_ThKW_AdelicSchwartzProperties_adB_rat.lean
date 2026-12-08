-- Prove2me | solution 1 for PositivityTheory.ThKW.AdelicSchwartzProperties.adB_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T17:07:23.382837+00:00
-- url     : https://prove2.me/submissions/5242402f-dbfe-4c91-a7a1-72abb15bfeb0

import Mathlib
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_OneAddPow
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_d7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilTransportAdelicSchwartzCmExtension
import Definitions.hex_4b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurLemmaHeisenbergCommutingThetaOperator
import Definitions.hex_5b.hex_2b.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ProjFacts
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_f8.hex_95.Thm_GlobalTheory_RatDarboux_matBC_one
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.AdelicSchwartzProperties
open PositivityTheory.ThKW.ModulusFactorDefinition PositivityTheory.ThKW.ModulusDerivativeNormalisation PositivityTheory.ThKW.PhaseFourierInjectivity GlobalTheory.ThetaTransform GlobalTheory.RatDarboux
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {nS nT N : ℕ}
namespace PositivityTheory.ThKW.AdelicSchwartzProperties
theorem _root_.solution (b : Module.Basis (Fin N) F (Matrix (Fin nT) (Fin nS) E)) (x : Matrix (Fin nT) (Fin nS) E) :
    (adB b).equivFun (ratWF x) = GlobalTheory.SWQ.rat (b.equivFun x) := by
  funext i
  have e : (ratWF x : WOF F E nS nT) = matBC (AF F) ((1 : AF F) ⊗ₜ[F] x) := (matBC_one (AF F) x).symm
  rw [Module.Basis.equivFun_apply, adB, Module.Basis.map_repr, LinearEquiv.trans_apply, e, LinearEquiv.symm_apply_apply,
    Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  rfl
end PositivityTheory.ThKW.AdelicSchwartzProperties
