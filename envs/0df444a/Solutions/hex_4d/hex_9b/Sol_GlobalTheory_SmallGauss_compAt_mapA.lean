-- Prove2me | solution 1 for GlobalTheory.SmallGauss.compAt_mapA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T17:08:08.071582+00:00
-- url     : https://prove2.me/submissions/921da1f6-1990-4d8a-b10d-2fa37e1d735b

import Mathlib
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_6a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenPtSSubset
import Definitions.hex_12.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmallModelThetaTransformInjectiveProductsStatement
import Definitions.hex_a0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtThetaTransformHeisenbergRealLineStatement
import Definitions.hex_82.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumThetaFunctionDerivativeComplexStructurStatement
import Definitions.hex_e2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeMapConj
import Definitions.hex_5b.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PureVacInj
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_47.hex_9c.Thm_GlobalTheory_TripleCplxAt_compAt_inc
import Theorems.hex_34.hex_27.Thm_P2M_GlobalTheory_TripleCplxAt_compAt_mul__e5b27301f7b5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.VacAny
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU GlobalTheory.WeilM
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB skewGram mulG colV adjV₁)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple Acts SInf At latAtV realAd evI)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.FlipMatch
noncomputable section
open GlobalTheory GlobalTheory.SmallGauss
open GlobalTheory.SmallDat GlobalTheory.TripleCplxAt
open scoped ComplexConjugate
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {i j : ℕ}
namespace GlobalTheory.SmallGauss
theorem _root_.solution (θ : InfFam D) (hθ : IsInfFam θ) (τ : D.what₂.Tau) (t : T) (e : Num G i j) (u : PtS G i j) :
    compAt θ τ (mapA t e u) = ((compAt θ τ u).submatrix id fun k => e (.inl k))ᵀ * gramAt D (spW₁ G i j) τ := by
  show compAt θ τ (HMul.hMul (colV e u)ᵀ ((spW₁ G i j).gram.map (incA D))) = _
  rw [compAt_mul', compAt_inc θ hθ]
  rfl
end GlobalTheory.SmallGauss
