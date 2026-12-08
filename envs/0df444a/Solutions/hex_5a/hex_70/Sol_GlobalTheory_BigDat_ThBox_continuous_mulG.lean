-- Prove2me | solution 1 for GlobalTheory.BigDat.ThBox.continuous_mulG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T05:41:35.433325+00:00
-- url     : https://prove2.me/submissions/14997aaa-f369-4658-8ade-2ce106d655c4

import Mathlib
import Definitions.hex_6b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenPtSubset
import Definitions.hex_ad.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTransportAdelicSchwartzThetaTrans
import Definitions.hex_f2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramHspOf
import Definitions.hex_5b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddCharStatement
import Definitions.hex_1d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSelfDualLatticeSpaceFormHermitianNondegStatement
import Definitions.hex_04.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianNegTraceZeroInvHermitianUnimodularStatement
import Definitions.hex_63.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaFunOMul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.VacAny
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU GlobalTheory.WeilM
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA skewGram mulG colV adjV₁)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple Acts SInf At latAtV realAd evI)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.BigDat
open GlobalTheory GlobalTheory.BigDat GlobalTheory.BigDat.ThBox
namespace GlobalTheory.BigDat.ThBox
theorem _root_.solution {D : D7} (S : HSp D) {n : ℕ} : Continuous (mulG S (n := n)) := by
  have : IsTopologicalRing (AE D) := IsModuleTopology.isTopologicalRing (AF D.host.F) (AE D)
  exact continuous_id.matrix_mul continuous_const
end GlobalTheory.BigDat.ThBox
