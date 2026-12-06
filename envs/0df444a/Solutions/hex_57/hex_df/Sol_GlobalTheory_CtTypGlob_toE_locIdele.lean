-- Prove2me | solution 1 for GlobalTheory.CtTypGlob.toE_locIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:49:00.944837+00:00
-- url     : https://prove2.me/submissions/525f8960-ed70-455f-9221-b7015a7dd32e

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_68.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLogHomIsMultipleOfLogAbs
import Definitions.hex_c7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesAboveAndNontrivialAbs
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_20.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullySplitPrimesDensityOneStatement
import Definitions.hex_6a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialOfDensityOneStatement
import Definitions.hex_04.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterUnramifiedAtGoodPlaces
import Theorems.hex_f0.hex_e4.Thm_GlobalTheory_CtTypGlob_equiv_extZero
import Theorems.hex_b2.hex_d8.Thm_GlobalTheory_LFun_coe_locIdele
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.CtTypGlob
open GlobalTheory.IdeleLogHom GlobalTheory.CtTyp GroundTheory.Global GroundTheory.Global.AdeleBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CtTypGlob
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) (x : (w.adicCompletion E)ˣ) :
    toE F E (locIdele F w x) = HeckeValGen.localIdele E w x := by
  refine Units.ext ?_
  change adeleTensorAlgEquivLeft F E (locIdele F w x : AF F ⊗[F] E) = _
  rw [coe_locIdele, map_add, map_sub, map_one, equiv_extZero, equiv_extZero, map_one, RingEquiv.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · change (1 : InfiniteAdeleRing E) - 0 + 0 = 1
    rw [sub_zero, add_zero]
  · change (1 : FiniteAdeleRing (𝓞 E) E) - 1 + Neutral.B1.finiteSingle E w x = HeckeValGen.finiteSingle E w x
    rw [sub_self, zero_add]
    rfl
end GlobalTheory.CtTypGlob
