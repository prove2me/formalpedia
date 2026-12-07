-- Prove2me | solution 1 for GlobalTheory.T.idele_decay_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:25:10.012955+00:00
-- url     : https://prove2.me/submissions/a9a65b1d-94b4-4fa5-a967-86a00a9a7307

import Mathlib
import Definitions.hex_98.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecayIntegrable
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_af.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecayIntegrableStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_53.hex_06.Thm_GlobalTheory_Grow_RapidDec_decay
import Theorems.hex_b1.hex_f3.Thm_GlobalTheory_IdeleTate_integrable_decay_mul_absE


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (s m : ℕ), 2 ≤ s → 0 < m →
    ∃ N : ℕ, ∀ μ : Measure (AE F E)ˣ, μ.IsHaarMeasure →
      Integrable (fun l => GlobalTheory.IdeleDecay.decay F E N m l * (absE F E l : ℝ) ^ s) μ := by
  first | exact @GlobalTheory.IdeleTate.integrable_decay_mul_absE | exact GlobalTheory.IdeleTate.integrable_decay_mul_absE | (intros; apply GlobalTheory.IdeleTate.integrable_decay_mul_absE <;> assumption)
end _root_.GlobalTheory.T
