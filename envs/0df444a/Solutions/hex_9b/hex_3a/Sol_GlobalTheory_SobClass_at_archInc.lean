-- Prove2me | solution 1 for GlobalTheory.SobClass.at_archInc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:11:46.61428+00:00
-- url     : https://prove2.me/submissions/b0185649-4b3d-476e-a56b-499c31f18b15

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_6e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSlice
import Theorems.hex_87.hex_92.Thm_GlobalTheory_SobClass_archInc_snd
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SobClass
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.SobClass
theorem _root_.solution (e : κ → mixedEmbedding.mixedSpace F) (i : κ) : At (evI F) (archInc F e i) := by
  intro u hu
  have h1 : u.1 = 0 := (InfiniteAdeleRing.ringEquiv_mixedSpace F).map_eq_zero_iff.1 hu
  show u * archInc F e i = 0
  refine Prod.ext ?_ ?_
  · show u.1 * (archInc F e i).1 = 0
    rw [h1, zero_mul]
  · show u.2 * (archInc F e i).2 = 0
    rw [archInc_snd, mul_zero]
end GlobalTheory.SobClass
