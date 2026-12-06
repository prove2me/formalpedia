-- Prove2me | solution 1 for GlobalTheory.ThetaDenom.isMulInt_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:33:03.049642+00:00
-- url     : https://prove2.me/submissions/8d32edda-ed44-4130-8860-ec6233a6329b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProof
import Definitions.hex_08.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulIntSingle
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open GlobalTheory GlobalTheory.ThetaDenom
namespace GlobalTheory.ThetaDenom
theorem _root_.solution {F : Type} [Field F] [NumberField F] {κ : Type} [DecidableEq κ] (K : ℕ) (i : κ) (t : AF F)
    (ht0 : t.1 = 0) (ht1 : ∀ v, ‖evFin F v t‖ ≤ 1) : IsMulInt F K (Pi.single i ((K : AF F) * t)) := by
  refine ⟨fun j => ?_, fun v j => ?_⟩
  · by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, show ((K : AF F) * t).1 = (K : AF F).1 * t.1 from rfl, ht0, mul_zero]
    · rw [Pi.single_eq_of_ne hj]; rfl
  · by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, map_mul, map_natCast, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (ht1 v)
    · rw [Pi.single_eq_of_ne hj, map_zero, norm_zero]; exact norm_nonneg _
end GlobalTheory.ThetaDenom
