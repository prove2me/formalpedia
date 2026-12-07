-- Prove2me | solution 1 for GlobalTheory.ThK.DblKer.regFam_of_not
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:51:33.159137+00:00
-- url     : https://prove2.me/submissions/2da571f0-3768-4847-93ec-558162cad339

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt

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
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DblKer
namespace GlobalTheory.ThK.DblKer
theorem _root_.solution {Y : Type} {Ei : ℂ → Y → ℂ} {s : ℂ}
    (h : ¬ ∀ y, ∃ c, Tendsto (fun t => Ei t y) (𝓝[≠] s) (𝓝 c)) (y : Y) : regFam Ei s y = 0 := by
  rw [regFam, dif_neg h]
end GlobalTheory.ThK.DblKer
