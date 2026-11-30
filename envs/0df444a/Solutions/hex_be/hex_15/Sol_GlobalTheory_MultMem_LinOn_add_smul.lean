-- Prove2me | solution 1 for GlobalTheory.MultMem.LinOn.add_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:59:47.231193+00:00
-- url     : https://prove2.me/submissions/d8b7f49b-71c5-4cf1-9c10-823f70d270b1

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_e3.hex_54.Def_Formalism_LocalToGlobal_IndefiniteReal_IndefiniteWeightData
import Definitions.hex_3d.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeTupleStatement
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryAdelicHeightCosetLeNormInfPow
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MultMem
variable {M : Type} [AddCommGroup M] [Module ℂ M] {S : Submodule ℂ M}
namespace GlobalTheory.MultMem
namespace LinOn
theorem _root_.solution {L L' : M → M} (h : LinOn S L) (h' : LinOn S L') (a : ℂ) :
    LinOn S fun f => L f + a • L' f := by
  refine ⟨fun f hf => S.add_mem (h.1 f hf) (S.smul_mem a (h'.1 f hf)), fun f hf g hg => ?_, fun c f hf => ?_⟩
  · show L (f + g) + a • L' (f + g) = (L f + a • L' f) + (L g + a • L' g)
    rw [h.2.1 f hf g hg, h'.2.1 f hf g hg, smul_add]
    abel
  · show L (c • f) + a • L' (c • f) = c • (L f + a • L' f)
    rw [h.2.2 c f hf, h'.2.2 c f hf, smul_add, smul_comm a c]
end LinOn
end GlobalTheory.MultMem
