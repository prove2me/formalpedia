-- Prove2me | solution 1 for GlobalTheory.ArchIsom.continuous_toMixed
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T03:14:01.336706+00:00
-- url     : https://prove2.me/submissions/388c0bdf-64ec-4542-960f-f5e2c9a59083

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionUnitaryCompactStatement
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_f3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosure
import Definitions.hex_77.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExtensionEmbeddingMixedSymmOfIsComplex
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepresentationIntegralAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open GlobalTheory.ArchUniq MeasureTheory
open scoped SchwartzMap Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchIsom
variable {F : Type} [Field F] [NumberField F]
theorem solution : Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace F) := by
  have e : ⇑(InfiniteAdeleRing.ringEquiv_mixedSpace F) = fun x => (fun (v : {w : InfinitePlace F // InfinitePlace.IsReal w}) => InfinitePlace.Completion.extensionEmbeddingOfIsReal v.2 (x v), fun (v : {w : InfinitePlace F // InfinitePlace.IsComplex w}) => InfinitePlace.Completion.extensionEmbedding v.1 (x v)) := funext (InfiniteAdeleRing.ringEquiv_mixedSpace_apply F)
  rw [e]
  exact Continuous.prodMk (continuous_pi fun v => (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal v.2).continuous.comp (continuous_apply _)) (continuous_pi fun v => (InfinitePlace.Completion.isometry_extensionEmbedding v.1).continuous.comp (continuous_apply _))
