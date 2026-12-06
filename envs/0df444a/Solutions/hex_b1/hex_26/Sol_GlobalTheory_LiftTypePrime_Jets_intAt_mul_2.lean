-- Prove2me | solution 2 for GlobalTheory.LiftTypePrime.Jets.intAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:44:05.044199+00:00
-- url     : https://prove2.me/submissions/399dd65f-f530-4bf1-84bb-11a2737b7874

import Mathlib
import Definitions.hex_03.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TranslateJets
import Definitions.hex_44.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableComb
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_09.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterTrivialNearOne
import Definitions.hex_19.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffInLetters
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelJetsOfTranslateJets
import Theorems.hex_b1.hex_48.Thm_GlobalTheory_LiftTypePrime_Jets_intAt_iff
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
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
open GlobalTheory GlobalTheory.LiftTypePrime GlobalTheory.LiftTypePrime.Jets
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta GlobalTheory.IndefiniteRowSideFullHecke.IntegralityWeylConditions GlobalTheory.GalTheta
variable {p : ℕ} [Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
namespace GlobalTheory.LiftTypePrime.Jets
theorem _root_.solution {x y : ℂ} (hx : IntAt lam x) (hy : IntAt lam y) : IntAt lam (x * y) := by
  obtain ⟨h, h1⟩ := intAt_iff.1 hx
  obtain ⟨h', h2⟩ := intAt_iff.1 hy
  refine intAt_iff.2 ⟨mul_mem h h', ?_⟩
  change ‖lam (⟨x, h⟩ * ⟨y, h'⟩)‖ ≤ 1
  rw [map_mul, norm_mul]
  exact mul_le_one₀ h1 (norm_nonneg _) h2
end GlobalTheory.LiftTypePrime.Jets
