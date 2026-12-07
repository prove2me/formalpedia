-- Prove2me | solution 1 for GlobalTheory.UnrTate.completion_norms.absNorm_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:51:23.918218+00:00
-- url     : https://prove2.me/submissions/6c6304a0-23b3-46b4-a8fe-0bdffc724763

import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntValuationNormEqSumResidueDegreeMul
import Definitions.hex_c4.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsEvEqProdNormZpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open GlobalTheory GlobalTheory.UnrTate GlobalTheory.UnrTate.completion_norms
open GroundTheory.Global.SemiLocal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.UnrTate.completion_norms
theorem _root_.solution (v : Pl F) (w : HeightOneSpectrum (𝓞 E)) [w.asIdeal.LiesOver v.asIdeal] :
    Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ w.asIdeal.inertiaDeg (𝓞 F) := by
  haveI : w.asIdeal.IsMaximal := w.isMaximal
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  rw [← Ideal.absNorm_relNorm (𝓞 F) (𝓞 E) w.asIdeal, Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal v.asIdeal, map_pow]
end GlobalTheory.UnrTate.completion_norms
